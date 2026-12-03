/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G026.Coordinates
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
def q11EdgeS001G026082P07U : Rat := ((798798006532409519107 : Rat) / 626628758992777980625)
def q11EdgeS001G026082P07LogArgument : Rat := ((643416614636418240881867459819746998077449 : Rat) / 392663601596829030923191746313852875390625)
def q11EdgeS001G026082P07AtanArgument : Rat := ((798798006532409519107 : Rat) / 73064077331250000000)
theorem q11EdgeS001G026082P07U_exact : q11EdgeS001G026082X - pinnedEdge 7 = q11EdgeS001G026082P07U := by
  have hBridge1 : q11EdgeS001G026082X = N3.frac (12030042883194277978481) (5013030071942223845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5013030071942223845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (626628758992777980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12030042883194277978481 : Int) * 32 - (36 : Int) * 5013030071942223845000) * (626628758992777980625 : Int) = (798798006532409519107 : Int) * 5013030071942223845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G026082X - pinnedEdge 7) = N3.frac (798798006532409519107) (626628758992777980625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G026082P07U = N3.frac (798798006532409519107) (626628758992777980625) := rfl
  have hInt9 : (626628758992777980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (626628758992777980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (798798006532409519107 : Int) * 626628758992777980625 = (798798006532409519107 : Int) * 626628758992777980625 := rfl
  have hBridge12 : (q11EdgeS001G026082X - pinnedEdge 7) = q11EdgeS001G026082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G026082P07LogArgument_exact : q11EdgeS001G026082P07U ^ 2 + q11EdgeS001G026082Y ^ 2 = q11EdgeS001G026082P07LogArgument := by
  have hBridge1 : q11EdgeS001G026082P07U = N3.frac (798798006532409519107) (626628758992777980625) := rfl
  have hInt2 : (626628758992777980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (626628758992777980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (392663601596829030923191746313852875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (798798006532409519107 : Int) * (798798006532409519107 : Int) * (392663601596829030923191746313852875390625 : Int) = (638078255240151360759640897319746998077449 : Int) * 626628758992777980625 * 626628758992777980625 := rfl
  have hBridge6 : (q11EdgeS001G026082P07U * q11EdgeS001G026082P07U) = N3.frac (638078255240151360759640897319746998077449) (392663601596829030923191746313852875390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07U ^ 2) = (q11EdgeS001G026082P07U * q11EdgeS001G026082P07U) := pow_two q11EdgeS001G026082P07U
  have hBridge8 : (q11EdgeS001G026082P07U ^ 2) = N3.frac (638078255240151360759640897319746998077449) (392663601596829030923191746313852875390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt10 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116902523730000000 : Int) * (116902523730000000 : Int) * (1005218820087882319163370870563463361 : Int) = (13666200054443213112900000000000000 : Int) * 1002606014388444769 * 1002606014388444769 := rfl
  have hBridge14 : (q11EdgeS001G026082Y * q11EdgeS001G026082Y) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G026082Y ^ 2) = (q11EdgeS001G026082Y * q11EdgeS001G026082Y) := pow_two q11EdgeS001G026082Y
  have hBridge16 : (q11EdgeS001G026082Y ^ 2) = N3.frac (13666200054443213112900000000000000) (1005218820087882319163370870563463361) := hBridge15.trans hBridge14
  have hInt17 : (392663601596829030923191746313852875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1005218820087882319163370870563463361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392663601596829030923191746313852875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((638078255240151360759640897319746998077449 : Int) * 1005218820087882319163370870563463361 + (13666200054443213112900000000000000 : Int) * 392663601596829030923191746313852875390625) * (392663601596829030923191746313852875390625 : Int) = (643416614636418240881867459819746998077449 : Int) * 392663601596829030923191746313852875390625 * 1005218820087882319163370870563463361 := rfl
  have hBridge21 : ((q11EdgeS001G026082P07U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = N3.frac (643416614636418240881867459819746998077449) (392663601596829030923191746313852875390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G026082P07LogArgument = N3.frac (643416614636418240881867459819746998077449) (392663601596829030923191746313852875390625) := rfl
  have hInt23 : (392663601596829030923191746313852875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (392663601596829030923191746313852875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (643416614636418240881867459819746998077449 : Int) * 392663601596829030923191746313852875390625 = (643416614636418240881867459819746998077449 : Int) * 392663601596829030923191746313852875390625 := rfl
  have hBridge26 : ((q11EdgeS001G026082P07U ^ 2) + (q11EdgeS001G026082Y ^ 2)) = q11EdgeS001G026082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G026082P07AtanArgument_exact : q11EdgeS001G026082P07U / q11EdgeS001G026082Y = q11EdgeS001G026082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G026082P07U = N3.frac (798798006532409519107) (626628758992777980625) := rfl
  have hBridge2 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
  have hInt3 : (626628758992777980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (73064077331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (116902523730000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (798798006532409519107 : Int) * 1002606014388444769 * (73064077331250000000 : Int) = (798798006532409519107 : Int) * 626628758992777980625 * (116902523730000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G026082P07U / q11EdgeS001G026082Y) = N3.frac (798798006532409519107) (73064077331250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G026082P07AtanArgument = N3.frac (798798006532409519107) (73064077331250000000) := rfl
  have hInt10 : (73064077331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (73064077331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (798798006532409519107 : Int) * 73064077331250000000 = (798798006532409519107 : Int) * 73064077331250000000 := rfl
  have hBridge13 : (q11EdgeS001G026082P07U / q11EdgeS001G026082Y) = q11EdgeS001G026082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G026082P07LogK : Int := 1
def q11EdgeS001G026082P07LogDown : Rat := ((450413564193 : Rat) / 549755813888)
def q11EdgeS001G026082P07LogUp : Rat := ((900827128387 : Rat) / 1099511627776)
def q11EdgeS001G026082P07LogY : Rat := ((-99342249695 : Rat) / 1000169378081)
theorem q11EdgeS001G026082P07LogK_exact : logRed q11EdgeS001G026082P07LogArgument = q11EdgeS001G026082P07LogK := by
  have hBridge1 : q11EdgeS001G026082P07LogArgument = N3.frac (643416614636418240881867459819746998077449) (392663601596829030923191746313852875390625) := rfl
  have hInt2 : (392663601596829030923191746313852875390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-177113373993743767569272580594631896454951 : Int) * 643416614636418240881867459819746998077449 + (290217089229715666730348161489080613538912 : Int) * 392663601596829030923191746313852875390625 = 1 := rfl
  have hBridge4 : q11EdgeS001G026082P07LogArgument.num = (643416614636418240881867459819746998077449 : Int) ∧ q11EdgeS001G026082P07LogArgument.den = (392663601596829030923191746313852875390625 : Nat) := N3.canonical hInt2 (-177113373993743767569272580594631896454951) (290217089229715666730348161489080613538912) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 643416614636418240881867459819746998077449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (643416614636418240881867459819746998077449 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 643416614636418240881867459819746998077449 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 392663601596829030923191746313852875390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (392663601596829030923191746313852875390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 392663601596829030923191746313852875390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (392663601596829030923191746313852875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392663601596829030923191746313852875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (643416614636418240881867459819746998077449 : Int) * 1 * (392663601596829030923191746313852875390625 : Int) = (643416614636418240881867459819746998077449 : Int) * 392663601596829030923191746313852875390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G026082P07LogArgument / pow2z (0 : Int)) = N3.frac (643416614636418240881867459819746998077449) (392663601596829030923191746313852875390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (392663601596829030923191746313852875390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392663601596829030923191746313852875390624 rfl
  have hInt41 : (4 : Int) * 392663601596829030923191746313852875390625 < (643416614636418240881867459819746998077449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 359595437521938598952835394203829492669846 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G026082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G026082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G026082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 643416614636418240881867459819746998077449 : Int) - (Nat.log2 392663601596829030923191746313852875390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G026082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G026082P07LogDown_exact : rdn (q11EdgeS001G026082P07LogArgument / pow2z q11EdgeS001G026082P07LogK) = q11EdgeS001G026082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G026082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P07LogArgument = N3.frac (643416614636418240881867459819746998077449) (392663601596829030923191746313852875390625) := rfl
  have hInt10 : (392663601596829030923191746313852875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (785327203193658061846383492627705750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643416614636418240881867459819746998077449 : Int) * 1 * (785327203193658061846383492627705750781250 : Int) = (643416614636418240881867459819746998077449 : Int) * 392663601596829030923191746313852875390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P07LogArgument / pow2z q11EdgeS001G026082P07LogK) = N3.frac (643416614636418240881867459819746998077449) (785327203193658061846383492627705750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (785327203193658061846383492627705750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900827128386 : Int) * 785327203193658061846383492627705750781250 ≤ (643416614636418240881867459819746998077449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 659806342484529745966924544973878956060924 rfl
  have hInt18 : (643416614636418240881867459819746998077449 : Int) * 1099511627776 < ((900827128386 : Int)+1) * 785327203193658061846383492627705750781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125520860709128315879458947653826794720325 rfl
  have hBridge19 : (rdn (q11EdgeS001G026082P07LogArgument / pow2z q11EdgeS001G026082P07LogK)) = N3.frac (900827128386) 1099511627776 := root129_rdn_cert (900827128386 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P07LogDown = N3.frac (450413564193) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900827128386 : Int) * 549755813888 = (450413564193 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G026082P07LogArgument / pow2z q11EdgeS001G026082P07LogK)) = q11EdgeS001G026082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P07LogUp_exact : rup (q11EdgeS001G026082P07LogArgument / pow2z q11EdgeS001G026082P07LogK) = q11EdgeS001G026082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G026082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G026082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G026082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P07LogArgument = N3.frac (643416614636418240881867459819746998077449) (392663601596829030923191746313852875390625) := rfl
  have hInt10 : (392663601596829030923191746313852875390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (785327203193658061846383492627705750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (643416614636418240881867459819746998077449 : Int) * 1 * (785327203193658061846383492627705750781250 : Int) = (643416614636418240881867459819746998077449 : Int) * 392663601596829030923191746313852875390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P07LogArgument / pow2z q11EdgeS001G026082P07LogK) = N3.frac (643416614636418240881867459819746998077449) (785327203193658061846383492627705750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (785327203193658061846383492627705750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900827128387 : Int)-1) * 785327203193658061846383492627705750781250 < (643416614636418240881867459819746998077449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 659806342484529745966924544973878956060923 rfl
  have hInt18 : (643416614636418240881867459819746998077449 : Int) * 1099511627776 ≤ (900827128387 : Int) * 785327203193658061846383492627705750781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 125520860709128315879458947653826794720326 rfl
  have hBridge19 : (rup (q11EdgeS001G026082P07LogArgument / pow2z q11EdgeS001G026082P07LogK)) = N3.frac (900827128387) 1099511627776 := root129_rup_cert (900827128387 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G026082P07LogUp = N3.frac (900827128387) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900827128387 : Int) * 1099511627776 = (900827128387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G026082P07LogArgument / pow2z q11EdgeS001G026082P07LogK)) = q11EdgeS001G026082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G026082P07LogY_exact : logCoordinate q11EdgeS001G026082P07LogDown = q11EdgeS001G026082P07LogY := by
  have hBridge1 : q11EdgeS001G026082P07LogDown = N3.frac (450413564193) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((450413564193 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-99342249695 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G026082P07LogDown - (1 : Rat)) = N3.frac (-99342249695) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((450413564193 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1000169378081 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G026082P07LogDown + (1 : Rat)) = N3.frac (1000169378081) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-99342249695 : Int) * 549755813888 * (1000169378081 : Int) = (-99342249695 : Int) * 549755813888 * (1000169378081 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G026082P07LogDown - (1 : Rat)) / (q11EdgeS001G026082P07LogDown + (1 : Rat))) = N3.frac (-99342249695) (1000169378081) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G026082P07LogDown = ((q11EdgeS001G026082P07LogDown - (1 : Rat)) / (q11EdgeS001G026082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G026082P07LogDown = N3.frac (-99342249695) (1000169378081) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hInt23 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-99342249695 : Int) * 1000169378081 = (-99342249695 : Int) * 1000169378081 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G026082P07LogDown = q11EdgeS001G026082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G026082P07LogH0 : Rat := ((696471096549639499714116980855997651427825971766501530712179483170289252623731084494711093346966284963850907731196712799868 : Rat) / 694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093)
def q11EdgeS001G026082P07LogH1 : Rat := ((232692137366946704728344535222009892262512003752827406624093093216777694730379826374767033868679111 : Rat) / 693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813)
def q11EdgeS001G026082P07LogH2 : Rat := ((698630792267543035816540650415566272667837794486678070172727286695173050208 : Rat) / 3468522861748142102974918625528231823390049874643804285197933520349140526665)
def q11EdgeS001G026082P07LogH3 : Rat := ((99833388040536183562033372355975535941988785773679 : Rat) / 693469635342591401270182232364438839762960594233653)
def q11EdgeS001G026082P07LogH4 : Rat := ((11092546576530451104005396 : Rat) / 99033539700242498001013539)
def q11EdgeS001G026082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P07LogP1 : Rat := ((9868882574463727593025 : Rat) / 1000338784850934323242561)
def q11EdgeS001G026082P07LogP2 : Rat := ((97394843268553811799989816173232760028650625 : Rat) / 1000677684477043869076742038043923289701241838721)
def q11EdgeS001G026082P07LogP3 : Rat := ((961178271575656591696168653028178270866199338037872334369911890625 : Rat) / 1001016698917212728131289646617094321324689718511920428628552242525004481)
def q11EdgeS001G026082P07LogP4 : Rat := ((9485755495306161746744260927886080359900100019821682733558075591214053689770858312890625 : Rat) / 1001355828210338164375797734814173894116525526710175095560884378144812924169807863110808974915841)
def q11EdgeS001G026082P07LogP5 : Rat := ((93613807113250525021131830977993054871302910613173458428216640942845210750844722612219888819693831861337890625 : Rat) / 1001695072395330619583635903624675177753260367442796241634598687234886571423785864535174865959424562413700079075204308801)
def q11EdgeS001G026082P07LogP6 : Rat := ((923863669749166656323933198047296037953062958306463248605864292431391833006045214944238696431382404766033221981477744325761962890625 : Rat) / 1002034431511113717796389733722504309654862854898600089520200272206116501702035939216177243027547417443968078191850826814087787460822509070079361)
theorem q11EdgeS001G026082P07LogH6_exact : hsum (q11EdgeS001G026082P07LogY ^ 2) 6 0 = q11EdgeS001G026082P07LogH6 := by
  have hBridge1 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hInt2 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99342249695 : Int) * (-99342249695 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1000169378081 * 1000169378081 := rfl
  have hBridge6 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07LogY ^ 2) = (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) := pow_two q11EdgeS001G026082P07LogY
  have hBridge8 : (q11EdgeS001G026082P07LogY ^ 2) = N3.frac (9868882574463727593025) (1000338784850934323242561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G026082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G026082P07LogH5_exact : hsum (q11EdgeS001G026082P07LogY ^ 2) 5 1 = q11EdgeS001G026082P07LogH5 := by
  have hBridge1 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hInt2 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99342249695 : Int) * (-99342249695 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1000169378081 * 1000169378081 := rfl
  have hBridge6 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07LogY ^ 2) = (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) := pow_two q11EdgeS001G026082P07LogY
  have hBridge8 : (q11EdgeS001G026082P07LogY ^ 2) = N3.frac (9868882574463727593025) (1000338784850934323242561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9868882574463727593025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1000338784850934323242561 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH6)) = q11EdgeS001G026082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P07LogY ^ 2) 5 0 q11EdgeS001G026082P07LogH6 q11EdgeS001G026082P07LogH5 q11EdgeS001G026082P07LogH6_exact hBridge32
theorem q11EdgeS001G026082P07LogH4_exact : hsum (q11EdgeS001G026082P07LogY ^ 2) 4 2 = q11EdgeS001G026082P07LogH4 := by
  have hBridge1 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hInt2 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99342249695 : Int) * (-99342249695 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1000169378081 * 1000169378081 := rfl
  have hBridge6 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07LogY ^ 2) = (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) := pow_two q11EdgeS001G026082P07LogY
  have hBridge8 : (q11EdgeS001G026082P07LogY ^ 2) = N3.frac (9868882574463727593025) (1000338784850934323242561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P07LogH4 = N3.frac (11092546576530451104005396) (99033539700242498001013539) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11003726633360277555668171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9868882574463727593025 : Int) * (1 : Int) * (11003726633360277555668171 : Int) = (9868882574463727593025 : Int) * 1000338784850934323242561 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH5) = N3.frac (9868882574463727593025) (11003726633360277555668171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11003726633360277555668171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99033539700242498001013539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11003726633360277555668171 + (9868882574463727593025 : Int) * 9) * (99033539700242498001013539 : Int) = (11092546576530451104005396 : Int) * 9 * 11003726633360277555668171 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH5)) = N3.frac (11092546576530451104005396) (99033539700242498001013539) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99033539700242498001013539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99033539700242498001013539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11092546576530451104005396 : Int) * 99033539700242498001013539 = (11092546576530451104005396 : Int) * 99033539700242498001013539 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH5)) = q11EdgeS001G026082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P07LogY ^ 2) 4 1 q11EdgeS001G026082P07LogH5 q11EdgeS001G026082P07LogH4 q11EdgeS001G026082P07LogH5_exact hBridge32
theorem q11EdgeS001G026082P07LogH3_exact : hsum (q11EdgeS001G026082P07LogY ^ 2) 3 3 = q11EdgeS001G026082P07LogH3 := by
  have hBridge1 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hInt2 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99342249695 : Int) * (-99342249695 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1000169378081 * 1000169378081 := rfl
  have hBridge6 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07LogY ^ 2) = (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) := pow_two q11EdgeS001G026082P07LogY
  have hBridge8 : (q11EdgeS001G026082P07LogY ^ 2) = N3.frac (9868882574463727593025) (1000338784850934323242561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P07LogH3 = N3.frac (99833388040536183562033372355975535941988785773679) (693469635342591401270182232364438839762960594233653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P07LogH4 = N3.frac (11092546576530451104005396) (99033539700242498001013539) := rfl
  have hInt19 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99033539700242498001013539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99067090763227343038597461766348405680422942033379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9868882574463727593025 : Int) * (11092546576530451104005396 : Int) * (99067090763227343038597461766348405680422942033379 : Int) = (109471039615548646205130084232447180223691962900 : Int) * 1000338784850934323242561 * 99033539700242498001013539 := rfl
  have hBridge23 : ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH4) = N3.frac (109471039615548646205130084232447180223691962900) (99067090763227343038597461766348405680422942033379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99067090763227343038597461766348405680422942033379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (693469635342591401270182232364438839762960594233653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99067090763227343038597461766348405680422942033379 + (109471039615548646205130084232447180223691962900 : Int) * 7) * (693469635342591401270182232364438839762960594233653 : Int) = (99833388040536183562033372355975535941988785773679 : Int) * 7 * 99067090763227343038597461766348405680422942033379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH4)) = N3.frac (99833388040536183562033372355975535941988785773679) (693469635342591401270182232364438839762960594233653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (693469635342591401270182232364438839762960594233653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (693469635342591401270182232364438839762960594233653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99833388040536183562033372355975535941988785773679 : Int) * 693469635342591401270182232364438839762960594233653 = (99833388040536183562033372355975535941988785773679 : Int) * 693469635342591401270182232364438839762960594233653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH4)) = q11EdgeS001G026082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P07LogY ^ 2) 3 2 q11EdgeS001G026082P07LogH4 q11EdgeS001G026082P07LogH3 q11EdgeS001G026082P07LogH4_exact hBridge32
theorem q11EdgeS001G026082P07LogH2_exact : hsum (q11EdgeS001G026082P07LogY ^ 2) 2 4 = q11EdgeS001G026082P07LogH2 := by
  have hBridge1 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hInt2 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99342249695 : Int) * (-99342249695 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1000169378081 * 1000169378081 := rfl
  have hBridge6 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07LogY ^ 2) = (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) := pow_two q11EdgeS001G026082P07LogY
  have hBridge8 : (q11EdgeS001G026082P07LogY ^ 2) = N3.frac (9868882574463727593025) (1000338784850934323242561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P07LogH2 = N3.frac (698630792267543035816540650415566272667837794486678070172727286695173050208) (3468522861748142102974918625528231823390049874643804285197933520349140526665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P07LogH3 = N3.frac (99833388040536183562033372355975535941988785773679) (693469635342591401270182232364438839762960594233653) := rfl
  have hInt19 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (693469635342591401270182232364438839762960594233653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (693704572349628420594983725105646364678009974928760857039586704069828105333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9868882574463727593025 : Int) * (99833388040536183562033372355975535941988785773679 : Int) * (693704572349628420594983725105646364678009974928760857039586704069828105333 : Int) = (985243983582923044311385061983981597965563911583442626628116525068988975 : Int) * 1000338784850934323242561 * 693469635342591401270182232364438839762960594233653 := rfl
  have hBridge23 : ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH3) = N3.frac (985243983582923044311385061983981597965563911583442626628116525068988975) (693704572349628420594983725105646364678009974928760857039586704069828105333) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (693704572349628420594983725105646364678009974928760857039586704069828105333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3468522861748142102974918625528231823390049874643804285197933520349140526665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 693704572349628420594983725105646364678009974928760857039586704069828105333 + (985243983582923044311385061983981597965563911583442626628116525068988975 : Int) * 5) * (3468522861748142102974918625528231823390049874643804285197933520349140526665 : Int) = (698630792267543035816540650415566272667837794486678070172727286695173050208 : Int) * 5 * 693704572349628420594983725105646364678009974928760857039586704069828105333 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH3)) = N3.frac (698630792267543035816540650415566272667837794486678070172727286695173050208) (3468522861748142102974918625528231823390049874643804285197933520349140526665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3468522861748142102974918625528231823390049874643804285197933520349140526665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3468522861748142102974918625528231823390049874643804285197933520349140526665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (698630792267543035816540650415566272667837794486678070172727286695173050208 : Int) * 3468522861748142102974918625528231823390049874643804285197933520349140526665 = (698630792267543035816540650415566272667837794486678070172727286695173050208 : Int) * 3468522861748142102974918625528231823390049874643804285197933520349140526665 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH3)) = q11EdgeS001G026082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P07LogY ^ 2) 2 3 q11EdgeS001G026082P07LogH3 q11EdgeS001G026082P07LogH2 q11EdgeS001G026082P07LogH3_exact hBridge32
theorem q11EdgeS001G026082P07LogH1_exact : hsum (q11EdgeS001G026082P07LogY ^ 2) 1 5 = q11EdgeS001G026082P07LogH1 := by
  have hBridge1 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hInt2 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99342249695 : Int) * (-99342249695 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1000169378081 * 1000169378081 := rfl
  have hBridge6 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07LogY ^ 2) = (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) := pow_two q11EdgeS001G026082P07LogY
  have hBridge8 : (q11EdgeS001G026082P07LogY ^ 2) = N3.frac (9868882574463727593025) (1000338784850934323242561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P07LogH1 = N3.frac (232692137366946704728344535222009892262512003752827406624093093216777694730379826374767033868679111) (693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P07LogH2 = N3.frac (698630792267543035816540650415566272667837794486678070172727286695173050208) (3468522861748142102974918625528231823390049874643804285197933520349140526665) := rfl
  have hInt19 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3468522861748142102974918625528231823390049874643804285197933520349140526665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9868882574463727593025 : Int) * (698630792267543035816540650415566272667837794486678070172727286695173050208 : Int) * (693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813 : Int) = (1378941050358588757535258479935722721594607082776959549528801865325909247154209996170160663119840 : Int) * 1000338784850934323242561 * 3468522861748142102974918625528231823390049874643804285197933520349140526665 := rfl
  have hBridge23 : ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH2) = N3.frac (1378941050358588757535258479935722721594607082776959549528801865325909247154209996170160663119840) (693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813 + (1378941050358588757535258479935722721594607082776959549528801865325909247154209996170160663119840 : Int) * 3) * (693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813 : Int) = (232692137366946704728344535222009892262512003752827406624093093216777694730379826374767033868679111 : Int) * 3 * 693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH2)) = N3.frac (232692137366946704728344535222009892262512003752827406624093093216777694730379826374767033868679111) (693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (232692137366946704728344535222009892262512003752827406624093093216777694730379826374767033868679111 : Int) * 693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813 = (232692137366946704728344535222009892262512003752827406624093093216777694730379826374767033868679111 : Int) * 693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH2)) = q11EdgeS001G026082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P07LogY ^ 2) 1 4 q11EdgeS001G026082P07LogH2 q11EdgeS001G026082P07LogH1 q11EdgeS001G026082P07LogH2_exact hBridge32
theorem q11EdgeS001G026082P07LogH0_exact : hsum (q11EdgeS001G026082P07LogY ^ 2) 0 6 = q11EdgeS001G026082P07LogH0 := by
  have hBridge1 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hInt2 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99342249695 : Int) * (-99342249695 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1000169378081 * 1000169378081 := rfl
  have hBridge6 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07LogY ^ 2) = (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) := pow_two q11EdgeS001G026082P07LogY
  have hBridge8 : (q11EdgeS001G026082P07LogY ^ 2) = N3.frac (9868882574463727593025) (1000338784850934323242561) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G026082P07LogH0 = N3.frac (696471096549639499714116980855997651427825971766501530712179483170289252623731084494711093346966284963850907731196712799868) (694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G026082P07LogH1 = N3.frac (232692137366946704728344535222009892262512003752827406624093093216777694730379826374767033868679111) (693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813) := rfl
  have hInt19 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9868882574463727593025 : Int) * (232692137366946704728344535222009892262512003752827406624093093216777694730379826374767033868679111 : Int) * (694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093 : Int) = (2296411379675380342657299644097753244816537128643735259402592916512858627047480371834911237085063211156752932080126800775 : Int) * 1000338784850934323242561 * 693939588949764347912427830226222508622752190010151341223692874054355356449676849135790619616677813 := rfl
  have hBridge23 : ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH1) = N3.frac (2296411379675380342657299644097753244816537128643735259402592916512858627047480371834911237085063211156752932080126800775) (694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093 + (2296411379675380342657299644097753244816537128643735259402592916512858627047480371834911237085063211156752932080126800775 : Int) * 1) * (694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093 : Int) = (696471096549639499714116980855997651427825971766501530712179483170289252623731084494711093346966284963850907731196712799868 : Int) * 1 * 694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH1)) = N3.frac (696471096549639499714116980855997651427825971766501530712179483170289252623731084494711093346966284963850907731196712799868) (694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (696471096549639499714116980855997651427825971766501530712179483170289252623731084494711093346966284963850907731196712799868 : Int) * 694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093 = (696471096549639499714116980855997651427825971766501530712179483170289252623731084494711093346966284963850907731196712799868 : Int) * 694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G026082P07LogY ^ 2) * q11EdgeS001G026082P07LogH1)) = q11EdgeS001G026082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G026082P07LogY ^ 2) 0 5 q11EdgeS001G026082P07LogH1 q11EdgeS001G026082P07LogH0 q11EdgeS001G026082P07LogH1_exact hBridge32
theorem q11EdgeS001G026082P07LogP0_exact : (q11EdgeS001G026082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P07LogP0 := by
  have hBridge1 : q11EdgeS001G026082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G026082P07LogP1_exact : (q11EdgeS001G026082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P07LogP1 := by
  have hBridge1 : q11EdgeS001G026082P07LogP1 = N3.frac (9868882574463727593025) (1000338784850934323242561) := rfl
  have hBridge2 : q11EdgeS001G026082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hInt4 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99342249695 : Int) * (-99342249695 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1000169378081 * 1000169378081 := rfl
  have hBridge8 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P07LogY ^ 2) = (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) := pow_two q11EdgeS001G026082P07LogY
  have hBridge10 : (q11EdgeS001G026082P07LogY ^ 2) = N3.frac (9868882574463727593025) (1000338784850934323242561) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9868882574463727593025 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1 * 1000338784850934323242561 := rfl
  have hBridge15 : (q11EdgeS001G026082P07LogP0 * (q11EdgeS001G026082P07LogY ^ 2)) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9868882574463727593025 : Int) * 1000338784850934323242561 = (9868882574463727593025 : Int) * 1000338784850934323242561 := rfl
  have hBridge19 : (q11EdgeS001G026082P07LogP0 * (q11EdgeS001G026082P07LogY ^ 2)) = q11EdgeS001G026082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P07LogY ^ 2) 0 q11EdgeS001G026082P07LogP0 q11EdgeS001G026082P07LogP1 q11EdgeS001G026082P07LogP0_exact hBridge19
theorem q11EdgeS001G026082P07LogP2_exact : (q11EdgeS001G026082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P07LogP2 := by
  have hBridge1 : q11EdgeS001G026082P07LogP2 = N3.frac (97394843268553811799989816173232760028650625) (1000677684477043869076742038043923289701241838721) := rfl
  have hBridge2 : q11EdgeS001G026082P07LogP1 = N3.frac (9868882574463727593025) (1000338784850934323242561) := rfl
  have hBridge3 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hInt4 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99342249695 : Int) * (-99342249695 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1000169378081 * 1000169378081 := rfl
  have hBridge8 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P07LogY ^ 2) = (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) := pow_two q11EdgeS001G026082P07LogY
  have hBridge10 : (q11EdgeS001G026082P07LogY ^ 2) = N3.frac (9868882574463727593025) (1000338784850934323242561) := hBridge9.trans hBridge8
  have hInt11 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1000677684477043869076742038043923289701241838721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9868882574463727593025 : Int) * (9868882574463727593025 : Int) * (1000677684477043869076742038043923289701241838721 : Int) = (97394843268553811799989816173232760028650625 : Int) * 1000338784850934323242561 * 1000338784850934323242561 := rfl
  have hBridge15 : (q11EdgeS001G026082P07LogP1 * (q11EdgeS001G026082P07LogY ^ 2)) = N3.frac (97394843268553811799989816173232760028650625) (1000677684477043869076742038043923289701241838721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1000677684477043869076742038043923289701241838721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1000677684477043869076742038043923289701241838721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97394843268553811799989816173232760028650625 : Int) * 1000677684477043869076742038043923289701241838721 = (97394843268553811799989816173232760028650625 : Int) * 1000677684477043869076742038043923289701241838721 := rfl
  have hBridge19 : (q11EdgeS001G026082P07LogP1 * (q11EdgeS001G026082P07LogY ^ 2)) = q11EdgeS001G026082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P07LogY ^ 2) 1 q11EdgeS001G026082P07LogP1 q11EdgeS001G026082P07LogP2 q11EdgeS001G026082P07LogP1_exact hBridge19
theorem q11EdgeS001G026082P07LogP3_exact : (q11EdgeS001G026082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P07LogP3 := by
  have hBridge1 : q11EdgeS001G026082P07LogP3 = N3.frac (961178271575656591696168653028178270866199338037872334369911890625) (1001016698917212728131289646617094321324689718511920428628552242525004481) := rfl
  have hBridge2 : q11EdgeS001G026082P07LogP2 = N3.frac (97394843268553811799989816173232760028650625) (1000677684477043869076742038043923289701241838721) := rfl
  have hBridge3 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hInt4 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99342249695 : Int) * (-99342249695 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1000169378081 * 1000169378081 := rfl
  have hBridge8 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P07LogY ^ 2) = (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) := pow_two q11EdgeS001G026082P07LogY
  have hBridge10 : (q11EdgeS001G026082P07LogY ^ 2) = N3.frac (9868882574463727593025) (1000338784850934323242561) := hBridge9.trans hBridge8
  have hInt11 : (1000677684477043869076742038043923289701241838721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001016698917212728131289646617094321324689718511920428628552242525004481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97394843268553811799989816173232760028650625 : Int) * (9868882574463727593025 : Int) * (1001016698917212728131289646617094321324689718511920428628552242525004481 : Int) = (961178271575656591696168653028178270866199338037872334369911890625 : Int) * 1000677684477043869076742038043923289701241838721 * 1000338784850934323242561 := rfl
  have hBridge15 : (q11EdgeS001G026082P07LogP2 * (q11EdgeS001G026082P07LogY ^ 2)) = N3.frac (961178271575656591696168653028178270866199338037872334369911890625) (1001016698917212728131289646617094321324689718511920428628552242525004481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001016698917212728131289646617094321324689718511920428628552242525004481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001016698917212728131289646617094321324689718511920428628552242525004481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (961178271575656591696168653028178270866199338037872334369911890625 : Int) * 1001016698917212728131289646617094321324689718511920428628552242525004481 = (961178271575656591696168653028178270866199338037872334369911890625 : Int) * 1001016698917212728131289646617094321324689718511920428628552242525004481 := rfl
  have hBridge19 : (q11EdgeS001G026082P07LogP2 * (q11EdgeS001G026082P07LogY ^ 2)) = q11EdgeS001G026082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P07LogY ^ 2) 2 q11EdgeS001G026082P07LogP2 q11EdgeS001G026082P07LogP3 q11EdgeS001G026082P07LogP2_exact hBridge19
theorem q11EdgeS001G026082P07LogP4_exact : (q11EdgeS001G026082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P07LogP4 := by
  have hBridge1 : q11EdgeS001G026082P07LogP4 = N3.frac (9485755495306161746744260927886080359900100019821682733558075591214053689770858312890625) (1001355828210338164375797734814173894116525526710175095560884378144812924169807863110808974915841) := rfl
  have hBridge2 : q11EdgeS001G026082P07LogP3 = N3.frac (961178271575656591696168653028178270866199338037872334369911890625) (1001016698917212728131289646617094321324689718511920428628552242525004481) := rfl
  have hBridge3 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hInt4 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99342249695 : Int) * (-99342249695 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1000169378081 * 1000169378081 := rfl
  have hBridge8 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P07LogY ^ 2) = (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) := pow_two q11EdgeS001G026082P07LogY
  have hBridge10 : (q11EdgeS001G026082P07LogY ^ 2) = N3.frac (9868882574463727593025) (1000338784850934323242561) := hBridge9.trans hBridge8
  have hInt11 : (1001016698917212728131289646617094321324689718511920428628552242525004481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001355828210338164375797734814173894116525526710175095560884378144812924169807863110808974915841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (961178271575656591696168653028178270866199338037872334369911890625 : Int) * (9868882574463727593025 : Int) * (1001355828210338164375797734814173894116525526710175095560884378144812924169807863110808974915841 : Int) = (9485755495306161746744260927886080359900100019821682733558075591214053689770858312890625 : Int) * 1001016698917212728131289646617094321324689718511920428628552242525004481 * 1000338784850934323242561 := rfl
  have hBridge15 : (q11EdgeS001G026082P07LogP3 * (q11EdgeS001G026082P07LogY ^ 2)) = N3.frac (9485755495306161746744260927886080359900100019821682733558075591214053689770858312890625) (1001355828210338164375797734814173894116525526710175095560884378144812924169807863110808974915841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001355828210338164375797734814173894116525526710175095560884378144812924169807863110808974915841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001355828210338164375797734814173894116525526710175095560884378144812924169807863110808974915841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9485755495306161746744260927886080359900100019821682733558075591214053689770858312890625 : Int) * 1001355828210338164375797734814173894116525526710175095560884378144812924169807863110808974915841 = (9485755495306161746744260927886080359900100019821682733558075591214053689770858312890625 : Int) * 1001355828210338164375797734814173894116525526710175095560884378144812924169807863110808974915841 := rfl
  have hBridge19 : (q11EdgeS001G026082P07LogP3 * (q11EdgeS001G026082P07LogY ^ 2)) = q11EdgeS001G026082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P07LogY ^ 2) 3 q11EdgeS001G026082P07LogP3 q11EdgeS001G026082P07LogP4 q11EdgeS001G026082P07LogP3_exact hBridge19
theorem q11EdgeS001G026082P07LogP5_exact : (q11EdgeS001G026082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P07LogP5 := by
  have hBridge1 : q11EdgeS001G026082P07LogP5 = N3.frac (93613807113250525021131830977993054871302910613173458428216640942845210750844722612219888819693831861337890625) (1001695072395330619583635903624675177753260367442796241634598687234886571423785864535174865959424562413700079075204308801) := rfl
  have hBridge2 : q11EdgeS001G026082P07LogP4 = N3.frac (9485755495306161746744260927886080359900100019821682733558075591214053689770858312890625) (1001355828210338164375797734814173894116525526710175095560884378144812924169807863110808974915841) := rfl
  have hBridge3 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hInt4 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99342249695 : Int) * (-99342249695 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1000169378081 * 1000169378081 := rfl
  have hBridge8 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P07LogY ^ 2) = (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) := pow_two q11EdgeS001G026082P07LogY
  have hBridge10 : (q11EdgeS001G026082P07LogY ^ 2) = N3.frac (9868882574463727593025) (1000338784850934323242561) := hBridge9.trans hBridge8
  have hInt11 : (1001355828210338164375797734814173894116525526710175095560884378144812924169807863110808974915841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1001695072395330619583635903624675177753260367442796241634598687234886571423785864535174865959424562413700079075204308801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9485755495306161746744260927886080359900100019821682733558075591214053689770858312890625 : Int) * (9868882574463727593025 : Int) * (1001695072395330619583635903624675177753260367442796241634598687234886571423785864535174865959424562413700079075204308801 : Int) = (93613807113250525021131830977993054871302910613173458428216640942845210750844722612219888819693831861337890625 : Int) * 1001355828210338164375797734814173894116525526710175095560884378144812924169807863110808974915841 * 1000338784850934323242561 := rfl
  have hBridge15 : (q11EdgeS001G026082P07LogP4 * (q11EdgeS001G026082P07LogY ^ 2)) = N3.frac (93613807113250525021131830977993054871302910613173458428216640942845210750844722612219888819693831861337890625) (1001695072395330619583635903624675177753260367442796241634598687234886571423785864535174865959424562413700079075204308801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1001695072395330619583635903624675177753260367442796241634598687234886571423785864535174865959424562413700079075204308801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001695072395330619583635903624675177753260367442796241634598687234886571423785864535174865959424562413700079075204308801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93613807113250525021131830977993054871302910613173458428216640942845210750844722612219888819693831861337890625 : Int) * 1001695072395330619583635903624675177753260367442796241634598687234886571423785864535174865959424562413700079075204308801 = (93613807113250525021131830977993054871302910613173458428216640942845210750844722612219888819693831861337890625 : Int) * 1001695072395330619583635903624675177753260367442796241634598687234886571423785864535174865959424562413700079075204308801 := rfl
  have hBridge19 : (q11EdgeS001G026082P07LogP4 * (q11EdgeS001G026082P07LogY ^ 2)) = q11EdgeS001G026082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P07LogY ^ 2) 4 q11EdgeS001G026082P07LogP4 q11EdgeS001G026082P07LogP5 q11EdgeS001G026082P07LogP4_exact hBridge19
theorem q11EdgeS001G026082P07LogP6_exact : (q11EdgeS001G026082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P07LogP6 := by
  have hBridge1 : q11EdgeS001G026082P07LogP6 = N3.frac (923863669749166656323933198047296037953062958306463248605864292431391833006045214944238696431382404766033221981477744325761962890625) (1002034431511113717796389733722504309654862854898600089520200272206116501702035939216177243027547417443968078191850826814087787460822509070079361) := rfl
  have hBridge2 : q11EdgeS001G026082P07LogP5 = N3.frac (93613807113250525021131830977993054871302910613173458428216640942845210750844722612219888819693831861337890625) (1001695072395330619583635903624675177753260367442796241634598687234886571423785864535174865959424562413700079075204308801) := rfl
  have hBridge3 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hInt4 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99342249695 : Int) * (-99342249695 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1000169378081 * 1000169378081 := rfl
  have hBridge8 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P07LogY ^ 2) = (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) := pow_two q11EdgeS001G026082P07LogY
  have hBridge10 : (q11EdgeS001G026082P07LogY ^ 2) = N3.frac (9868882574463727593025) (1000338784850934323242561) := hBridge9.trans hBridge8
  have hInt11 : (1001695072395330619583635903624675177753260367442796241634598687234886571423785864535174865959424562413700079075204308801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002034431511113717796389733722504309654862854898600089520200272206116501702035939216177243027547417443968078191850826814087787460822509070079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93613807113250525021131830977993054871302910613173458428216640942845210750844722612219888819693831861337890625 : Int) * (9868882574463727593025 : Int) * (1002034431511113717796389733722504309654862854898600089520200272206116501702035939216177243027547417443968078191850826814087787460822509070079361 : Int) = (923863669749166656323933198047296037953062958306463248605864292431391833006045214944238696431382404766033221981477744325761962890625 : Int) * 1001695072395330619583635903624675177753260367442796241634598687234886571423785864535174865959424562413700079075204308801 * 1000338784850934323242561 := rfl
  have hBridge15 : (q11EdgeS001G026082P07LogP5 * (q11EdgeS001G026082P07LogY ^ 2)) = N3.frac (923863669749166656323933198047296037953062958306463248605864292431391833006045214944238696431382404766033221981477744325761962890625) (1002034431511113717796389733722504309654862854898600089520200272206116501702035939216177243027547417443968078191850826814087787460822509070079361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002034431511113717796389733722504309654862854898600089520200272206116501702035939216177243027547417443968078191850826814087787460822509070079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002034431511113717796389733722504309654862854898600089520200272206116501702035939216177243027547417443968078191850826814087787460822509070079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (923863669749166656323933198047296037953062958306463248605864292431391833006045214944238696431382404766033221981477744325761962890625 : Int) * 1002034431511113717796389733722504309654862854898600089520200272206116501702035939216177243027547417443968078191850826814087787460822509070079361 = (923863669749166656323933198047296037953062958306463248605864292431391833006045214944238696431382404766033221981477744325761962890625 : Int) * 1002034431511113717796389733722504309654862854898600089520200272206116501702035939216177243027547417443968078191850826814087787460822509070079361 := rfl
  have hBridge19 : (q11EdgeS001G026082P07LogP5 * (q11EdgeS001G026082P07LogY ^ 2)) = q11EdgeS001G026082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P07LogY ^ 2) 5 q11EdgeS001G026082P07LogP5 q11EdgeS001G026082P07LogP6 q11EdgeS001G026082P07LogP5_exact hBridge19
def q11EdgeS001G026082P07LogPositive : QI := ⟨((542981907381 : Rat) / 1099511627776), ((542981907383 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082P07LogPositive_exact : logPos q11EdgeS001G026082P07LogArgument q11EdgeS001G026082P07LogK = q11EdgeS001G026082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G026082P07LogArgument q11EdgeS001G026082P07LogK q11EdgeS001G026082P07LogDown q11EdgeS001G026082P07LogUp q11EdgeS001G026082P07LogY q11EdgeS001G026082P07LogH0 q11EdgeS001G026082P07LogP6 q11EdgeS001G026082P07LogPositive
    q11EdgeS001G026082P07LogDown_exact q11EdgeS001G026082P07LogUp_exact q11EdgeS001G026082P07LogY_exact q11EdgeS001G026082P07LogH0_exact q11EdgeS001G026082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P07LogDown = N3.frac (450413564193) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G026082P07LogUp = N3.frac (900827128387) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G026082P07LogY = N3.frac (-99342249695) (1000169378081) := rfl
  have hBridge7 : q11EdgeS001G026082P07LogH0 = N3.frac (696471096549639499714116980855997651427825971766501530712179483170289252623731084494711093346966284963850907731196712799868) (694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093) := rfl
  have hBridge8 : q11EdgeS001G026082P07LogP6 = N3.frac (923863669749166656323933198047296037953062958306463248605864292431391833006045214944238696431382404766033221981477744325761962890625) (1002034431511113717796389733722504309654862854898600089520200272206116501702035939216177243027547417443968078191850826814087787460822509070079361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (450413564193 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450413564192 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G026082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1000169378081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000169378080 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-99342249695 : Int) * 1 < (0 : Int) * 1000169378081 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99342249694 rfl
  have hBridge16 : q11EdgeS001G026082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G026082P07LogY) = N3.frac (99342249695) (1000169378081) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-99342249695) (1000169378081))
  have hInt18 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (694292263146016987052837673978872441542127768162701650736121572129568726245301862312106678565807599965172561591636377306924797840080533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-99342249695 : Int) * (696471096549639499714116980855997651427825971766501530712179483170289252623731084494711093346966284963850907731196712799868 : Int) * (694292263146016987052837673978872441542127768162701650736121572129568726245301862312106678565807599965172561591636377306924797840080533 : Int) = (-69189005578784740142834690228636053526476660958233815300609045394758925139521627278406732342160777951625400924584949784127689419040260 : Int) * 1000169378081 * 694174685169964119371459681211899898183009434637857795452776890253776393996683604122876182109881221752694154799116585999093 := rfl
  have hBridge22 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogH0) = N3.frac (-69189005578784740142834690228636053526476660958233815300609045394758925139521627278406732342160777951625400924584949784127689419040260) (694292263146016987052837673978872441542127768162701650736121572129568726245301862312106678565807599965172561591636377306924797840080533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (694292263146016987052837673978872441542127768162701650736121572129568726245301862312106678565807599965172561591636377306924797840080533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (694292263146016987052837673978872441542127768162701650736121572129568726245301862312106678565807599965172561591636377306924797840080533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-69189005578784740142834690228636053526476660958233815300609045394758925139521627278406732342160777951625400924584949784127689419040260 : Int) * (694292263146016987052837673978872441542127768162701650736121572129568726245301862312106678565807599965172561591636377306924797840080533 : Int) = (-138378011157569480285669380457272107052953321916467630601218090789517850279043254556813464684321555903250801849169899568255378838080520 : Int) * 1 * 694292263146016987052837673978872441542127768162701650736121572129568726245301862312106678565807599965172561591636377306924797840080533 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogH0)) = N3.frac (-138378011157569480285669380457272107052953321916467630601218090789517850279043254556813464684321555903250801849169899568255378838080520) (694292263146016987052837673978872441542127768162701650736121572129568726245301862312106678565807599965172561591636377306924797840080533) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1002034431511113717796389733722504309654862854898600089520200272206116501702035939216177243027547417443968078191850826814087787460822509070079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1002204154180218996168082861764330328421346425341280995852949631938958451351556663297354711773127294055671243429960220456971820994028159049347256136683886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99342249695 : Int) * (923863669749166656323933198047296037953062958306463248605864292431391833006045214944238696431382404766033221981477744325761962890625 : Int) * (1002204154180218996168082861764330328421346425341280995852949631938958451351556663297354711773127294055671243429960220456971820994028159049347256136683886241 : Int) = (91778695364360731990700422564914369421917377094136046375344631180003826130870286187450506082567696288296830392749324741895214338613792724609375 : Int) * 1000169378081 * 1002034431511113717796389733722504309654862854898600089520200272206116501702035939216177243027547417443968078191850826814087787460822509070079361 := rfl
  have hBridge32 : ((-q11EdgeS001G026082P07LogY) * q11EdgeS001G026082P07LogP6) = N3.frac (91778695364360731990700422564914369421917377094136046375344631180003826130870286187450506082567696288296830392749324741895214338613792724609375) (1002204154180218996168082861764330328421346425341280995852949631938958451351556663297354711773127294055671243429960220456971820994028159049347256136683886241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1000169378081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-99342249695 : Int) * (-99342249695 : Int) * (1000338784850934323242561 : Int) = (9868882574463727593025 : Int) * 1000169378081 * 1000169378081 := rfl
  have hBridge37 : (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) = N3.frac (9868882574463727593025) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G026082P07LogY ^ 2) = (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogY) := pow_two q11EdgeS001G026082P07LogY
  have hBridge39 : (q11EdgeS001G026082P07LogY ^ 2) = N3.frac (9868882574463727593025) (1000338784850934323242561) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1000338784850934323242561 - (9868882574463727593025 : Int) * 1) * (1000338784850934323242561 : Int) = (990469902276470595649536 : Int) * 1 * 1000338784850934323242561 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G026082P07LogY ^ 2)) = N3.frac (990469902276470595649536) (1000338784850934323242561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1002204154180218996168082861764330328421346425341280995852949631938958451351556663297354711773127294055671243429960220456971820994028159049347256136683886241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1000338784850934323242561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (992316868729502240120350804463460829885193177707626978180831523254092591685402175812225208270022443944702406752627257262217907159753967737590550211084681216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (990469902276470595649536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (91778695364360731990700422564914369421917377094136046375344631180003826130870286187450506082567696288296830392749324741895214338613792724609375 : Int) * 1000338784850934323242561 * (992316868729502240120350804463460829885193177707626978180831523254092591685402175812225208270022443944702406752627257262217907159753967737590550211084681216 : Int) = (91778695364360731990700422564914369421917377094136046375344631180003826130870286187450506082567696288296830392749324741895214338613792724609375 : Int) * 1002204154180218996168082861764330328421346425341280995852949631938958451351556663297354711773127294055671243429960220456971820994028159049347256136683886241 * (990469902276470595649536 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G026082P07LogY) * q11EdgeS001G026082P07LogP6) / ((1 : Rat) - (q11EdgeS001G026082P07LogY ^ 2))) = N3.frac (91778695364360731990700422564914369421917377094136046375344631180003826130870286187450506082567696288296830392749324741895214338613792724609375) (992316868729502240120350804463460829885193177707626978180831523254092591685402175812225208270022443944702406752627257262217907159753967737590550211084681216) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (992316868729502240120350804463460829885193177707626978180831523254092591685402175812225208270022443944702406752627257262217907159753967737590550211084681216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (496158434364751120060175402231730414942596588853813489090415761627046295842701087906112604135011221972351203376313628631108953579876983868795275105542340608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (91778695364360731990700422564914369421917377094136046375344631180003826130870286187450506082567696288296830392749324741895214338613792724609375 : Int) * (496158434364751120060175402231730414942596588853813489090415761627046295842701087906112604135011221972351203376313628631108953579876983868795275105542340608 : Int) = (91778695364360731990700422564914369421917377094136046375344631180003826130870286187450506082567696288296830392749324741895214338613792724609375 : Int) * 1 * 992316868729502240120350804463460829885193177707626978180831523254092591685402175812225208270022443944702406752627257262217907159753967737590550211084681216 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G026082P07LogY) * q11EdgeS001G026082P07LogP6) / ((1 : Rat) - (q11EdgeS001G026082P07LogY ^ 2)))) = N3.frac (91778695364360731990700422564914369421917377094136046375344631180003826130870286187450506082567696288296830392749324741895214338613792724609375) (496158434364751120060175402231730414942596588853813489090415761627046295842701087906112604135011221972351203376313628631108953579876983868795275105542340608) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G026082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G026082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G026082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G026082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((900827128387 : Int) * 549755813888 - (450413564193 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G026082P07LogUp - q11EdgeS001G026082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900827128386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450413564193 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (900827128386 : Int) = (1 : Int) * 1099511627776 * (450413564193 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G026082P07LogUp - q11EdgeS001G026082P07LogDown) / q11EdgeS001G026082P07LogDown) = N3.frac (1) (900827128386) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (694292263146016987052837673978872441542127768162701650736121572129568726245301862312106678565807599965172561591636377306924797840080533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (496158434364751120060175402231730414942596588853813489090415761627046295842701087906112604135011221972351203376313628631108953579876983868795275105542340608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (38204199446085836244633505971843241950579937341743638659962013645282564779887983768770670518395864091871042659976149404595389425650527757897236183126760226816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-138378011157569480285669380457272107052953321916467630601218090789517850279043254556813464684321555903250801849169899568255378838080520 : Int) * 496158434364751120060175402231730414942596588853813489090415761627046295842701087906112604135011221972351203376313628631108953579876983868795275105542340608 - (91778695364360731990700422564914369421917377094136046375344631180003826130870286187450506082567696288296830392749324741895214338613792724609375 : Int) * 694292263146016987052837673978872441542127768162701650736121572129568726245301862312106678565807599965172561591636377306924797840080533) * (38204199446085836244633505971843241950579937341743638659962013645282564779887983768770670518395864091871042659976149404595389425650527757897236183126760226816 : Int) = (-7614403066032078118780236670228720187826838616873628916479588392227264869304719108138541279540197671695057796950961465015839620691498936936845249333176512915 : Int) * 694292263146016987052837673978872441542127768162701650736121572129568726245301862312106678565807599965172561591636377306924797840080533 * 496158434364751120060175402231730414942596588853813489090415761627046295842701087906112604135011221972351203376313628631108953579876983868795275105542340608 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P07LogY) * q11EdgeS001G026082P07LogP6) / ((1 : Rat) - (q11EdgeS001G026082P07LogY ^ 2))))) = N3.frac (-7614403066032078118780236670228720187826838616873628916479588392227264869304719108138541279540197671695057796950961465015839620691498936936845249333176512915) (38204199446085836244633505971843241950579937341743638659962013645282564779887983768770670518395864091871042659976149404595389425650527757897236183126760226816) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G026082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (38204199446085836244633505971843241950579937341743638659962013645282564779887983768770670518395864091871042659976149404595389425650527757897236183126760226816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18217181895296972391430619226380940413751572295066661195736891577378542318290702709565482386777813001571198778141092970178312981438888434361093608439808000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7614403066032078118780236670228720187826838616873628916479588392227264869304719108138541279540197671695057796950961465015839620691498936936845249333176512915 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 38204199446085836244633505971843241950579937341743638659962013645282564779887983768770670518395864091871042659976149404595389425650527757897236183126760226816) * (18217181895296972391430619226380940413751572295066661195736891577378542318290702709565482386777813001571198778141092970178312981438888434361093608439808000000000000000000000 : Int) = (8996357949052879138944903236966173257562935695634149618638598677094334693487205207414791406154442087357687118476398496027414942215142105864926062917812395424228958424212561 : Int) * 38204199446085836244633505971843241950579937341743638659962013645282564779887983768770670518395864091871042659976149404595389425650527757897236183126760226816 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P07LogY) * q11EdgeS001G026082P07LogP6) / ((1 : Rat) - (q11EdgeS001G026082P07LogY ^ 2))))) + ((q11EdgeS001G026082P07LogK : Rat) * L2.lo)) = N3.frac (8996357949052879138944903236966173257562935695634149618638598677094334693487205207414791406154442087357687118476398496027414942215142105864926062917812395424228958424212561) (18217181895296972391430619226380940413751572295066661195736891577378542318290702709565482386777813001571198778141092970178312981438888434361093608439808000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (694292263146016987052837673978872441542127768162701650736121572129568726245301862312106678565807599965172561591636377306924797840080533 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (496158434364751120060175402231730414942596588853813489090415761627046295842701087906112604135011221972351203376313628631108953579876983868795275105542340608 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (38204199446085836244633505971843241950579937341743638659962013645282564779887983768770670518395864091871042659976149404595389425650527757897236183126760226816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-138378011157569480285669380457272107052953321916467630601218090789517850279043254556813464684321555903250801849169899568255378838080520 : Int) * 496158434364751120060175402231730414942596588853813489090415761627046295842701087906112604135011221972351203376313628631108953579876983868795275105542340608 + (91778695364360731990700422564914369421917377094136046375344631180003826130870286187450506082567696288296830392749324741895214338613792724609375 : Int) * 694292263146016987052837673978872441542127768162701650736121572129568726245301862312106678565807599965172561591636377306924797840080533) * (38204199446085836244633505971843241950579937341743638659962013645282564779887983768770670518395864091871042659976149404595389425650527757897236183126760226816 : Int) = (-7614403066017944199694125117502152322751841803982653640407091441085461796102998518914387255467330293758342371722563753135356224681247073928698725253586669165 : Int) * 694292263146016987052837673978872441542127768162701650736121572129568726245301862312106678565807599965172561591636377306924797840080533 * 496158434364751120060175402231730414942596588853813489090415761627046295842701087906112604135011221972351203376313628631108953579876983868795275105542340608 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P07LogY) * q11EdgeS001G026082P07LogP6) / ((1 : Rat) - (q11EdgeS001G026082P07LogY ^ 2))))) = N3.frac (-7614403066017944199694125117502152322751841803982653640407091441085461796102998518914387255467330293758342371722563753135356224681247073928698725253586669165) (38204199446085836244633505971843241950579937341743638659962013645282564779887983768770670518395864091871042659976149404595389425650527757897236183126760226816) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (38204199446085836244633505971843241950579937341743638659962013645282564779887983768770670518395864091871042659976149404595389425650527757897236183126760226816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900827128386 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12734733148695278748211168657281080650193312447247879553320671215094188259962661256256890172798621363957014219992049801531796475216842585965745394375586742272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-7614403066017944199694125117502152322751841803982653640407091441085461796102998518914387255467330293758342371722563753135356224681247073928698725253586669165 : Int) * 900827128386 + (1 : Int) * 38204199446085836244633505971843241950579937341743638659962013645282564779887983768770670518395864091871042659976149404595389425650527757897236183126760226816) * (12734733148695278748211168657281080650193312447247879553320671215094188259962661256256890172798621363957014219992049801531796475216842585965745394375586742272 : Int) = (-2538134355325178021816486889682098687809198978423235430023638961087548093915569685842298811390901419380527977178377941339482598401152124797900192199829636303 : Int) * 38204199446085836244633505971843241950579937341743638659962013645282564779887983768770670518395864091871042659976149404595389425650527757897236183126760226816 * 900827128386 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P07LogY) * q11EdgeS001G026082P07LogP6) / ((1 : Rat) - (q11EdgeS001G026082P07LogY ^ 2))))) + ((q11EdgeS001G026082P07LogUp - q11EdgeS001G026082P07LogDown) / q11EdgeS001G026082P07LogDown)) = N3.frac (-2538134355325178021816486889682098687809198978423235430023638961087548093915569685842298811390901419380527977178377941339482598401152124797900192199829636303) (12734733148695278748211168657281080650193312447247879553320671215094188259962661256256890172798621363957014219992049801531796475216842585965745394375586742272) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G026082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12734733148695278748211168657281080650193312447247879553320671215094188259962661256256890172798621363957014219992049801531796475216842585965745394375586742272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6072393965098990797143539742126980137917190765022220398578963859126180772763567569855160795592604333857066259380364323392770993812962811453697869479936000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2538134355325178021816486889682098687809198978423235430023638961087548093915569685842298811390901419380527977178377941339482598401152124797900192199829636303 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 12734733148695278748211168657281080650193312447247879553320671215094188259962661256256890172798621363957014219992049801531796475216842585965745394375586742272) * (6072393965098990797143539742126980137917190765022220398578963859126180772763567569855160795592604333857066259380364323392770993812962811453697869479936000000000000000000000 : Int) = (2998785983026613814888884530677571954741239691980093957485584567256307986153610776169661209924536058061693953167794476164205578016342863964491126514999744487223600514790373 : Int) * 12734733148695278748211168657281080650193312447247879553320671215094188259962661256256890172798621363957014219992049801531796475216842585965745394375586742272 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P07LogY) * q11EdgeS001G026082P07LogP6) / ((1 : Rat) - (q11EdgeS001G026082P07LogY ^ 2))))) + ((q11EdgeS001G026082P07LogUp - q11EdgeS001G026082P07LogDown) / q11EdgeS001G026082P07LogDown)) + ((q11EdgeS001G026082P07LogK : Rat) * L2.hi)) = N3.frac (2998785983026613814888884530677571954741239691980093957485584567256307986153610776169661209924536058061693953167794476164205578016342863964491126514999744487223600514790373) (6072393965098990797143539742126980137917190765022220398578963859126180772763567569855160795592604333857066259380364323392770993812962811453697869479936000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18217181895296972391430619226380940413751572295066661195736891577378542318290702709565482386777813001571198778141092970178312981438888434361093608439808000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (542981907381 : Int) * 18217181895296972391430619226380940413751572295066661195736891577378542318290702709565482386777813001571198778141092970178312981438888434361093608439808000000000000000000000 ≤ (8996357949052879138944903236966173257562935695634149618638598677094334693487205207414791406154442087357687118476398496027414942215142105864926062917812395424228958424212561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3717317027209266389234954709327882808907311158339686002597484896955662554890503708389285678903491952744564921670338293875384036853944216915991628460908146722980876135694336 rfl
  have hInt115 : (8996357949052879138944903236966173257562935695634149618638598677094334693487205207414791406154442087357687118476398496027414942215142105864926062917812395424228958424212561 : Int) * 1099511627776 < ((542981907381 : Int)+1) * 18217181895296972391430619226380940413751572295066661195736891577378542318290702709565482386777813001571198778141092970178312981438888434361093608439808000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14499864868087706002195664517053057604844261136726975193139406680422879763400199001176196707874321048826633856470754676302928944584944217445101979978899853277019123864305663 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P07LogY) * q11EdgeS001G026082P07LogP6) / ((1 : Rat) - (q11EdgeS001G026082P07LogY ^ 2))))) + ((q11EdgeS001G026082P07LogK : Rat) * L2.lo))) = N3.frac (542981907381) 1099511627776 := root129_rdn_cert (542981907381 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6072393965098990797143539742126980137917190765022220398578963859126180772763567569855160795592604333857066259380364323392770993812962811453697869479936000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((542981907383 : Int)-1) * 6072393965098990797143539742126980137917190765022220398578963859126180772763567569855160795592604333857066259380364323392770993812962811453697869479936000000000000000000000 < (2998785983026613814888884530677571954741239691980093957485584567256307986153610776169661209924536058061693953167794476164205578016342863964491126514999744487223600514790373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5048501261542728474974855243000992246292958151202749029310560251648419287245253003391367110470207402351846393256231979761835168357265830649989482083751436900714580644200447 rfl
  have hInt119 : (2998785983026613814888884530677571954741239691980093957485584567256307986153610776169661209924536058061693953167794476164205578016342863964491126514999744487223600514790373 : Int) * 1099511627776 ≤ (542981907383 : Int) * 6072393965098990797143539742126980137917190765022220398578963859126180772763567569855160795592604333857066259380364323392770993812962811453697869479936000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1023892703556262322168684499125987891624232613819471369268403607477761485518314566463793685122396931505219866124132343630935825455696980803708387396184563099285419355799552 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P07LogY) * q11EdgeS001G026082P07LogP6) / ((1 : Rat) - (q11EdgeS001G026082P07LogY ^ 2))))) + ((q11EdgeS001G026082P07LogUp - q11EdgeS001G026082P07LogDown) / q11EdgeS001G026082P07LogDown)) + ((q11EdgeS001G026082P07LogK : Rat) * L2.hi))) = N3.frac (542981907383) 1099511627776 := root129_rup_cert (542981907383 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G026082P07LogPositive.lo = N3.frac (542981907381) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G026082P07LogPositive.hi = N3.frac (542981907383) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (542981907381 : Int) * 1099511627776 = (542981907381 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G026082P07LogY) * q11EdgeS001G026082P07LogP6) / ((1 : Rat) - (q11EdgeS001G026082P07LogY ^ 2))))) + ((q11EdgeS001G026082P07LogK : Rat) * L2.lo))) = q11EdgeS001G026082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (542981907383 : Int) * 1099511627776 = (542981907383 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G026082P07LogY * q11EdgeS001G026082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G026082P07LogY) * q11EdgeS001G026082P07LogP6) / ((1 : Rat) - (q11EdgeS001G026082P07LogY ^ 2))))) + ((q11EdgeS001G026082P07LogUp - q11EdgeS001G026082P07LogDown) / q11EdgeS001G026082P07LogDown)) + ((q11EdgeS001G026082P07LogK : Rat) * L2.hi))) = q11EdgeS001G026082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G026082P07LogValue : QI := ⟨((542981907381 : Rat) / 1099511627776), ((542981907383 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G026082P07LogValue_exact : logI q11EdgeS001G026082P07LogArgument = q11EdgeS001G026082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G026082P07LogArgument q11EdgeS001G026082P07LogK q11EdgeS001G026082P07LogPositive q11EdgeS001G026082P07LogValue q11EdgeS001G026082P07LogK_exact q11EdgeS001G026082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P07LogArgument = N3.frac (643416614636418240881867459819746998077449) (392663601596829030923191746313852875390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (392663601596829030923191746313852875390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392663601596829030923191746313852875390624 rfl
  have hInt7 : (0 : Int) * 392663601596829030923191746313852875390625 < (643416614636418240881867459819746998077449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643416614636418240881867459819746998077448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G026082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P07LogPositive.lo = N3.frac (542981907381) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G026082P07LogPositive.hi = N3.frac (542981907383) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G026082P07LogValue.lo = N3.frac (542981907381) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G026082P07LogValue.hi = N3.frac (542981907383) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (542981907381 : Int) * 1099511627776 = (542981907381 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G026082P07LogPositive.lo = q11EdgeS001G026082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (542981907383 : Int) * 1099511627776 = (542981907383 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G026082P07LogPositive.hi = q11EdgeS001G026082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G026082P07AtanMagnitude : Rat := ((798798006532409519107 : Rat) / 73064077331250000000)
def q11EdgeS001G026082P07AtanReduced : Rat := ((73064077331250000000 : Rat) / 798798006532409519107)
def q11EdgeS001G026082P07AtanRatio : Rat := ((73064077331250000000 : Rat) / 798798006532409519107)
def q11EdgeS001G026082P07AtanDown : Rat := ((100569608263 : Rat) / 1099511627776)
def q11EdgeS001G026082P07AtanUp : Rat := ((12571201033 : Rat) / 137438953472)
def q11EdgeS001G026082P07AtanIndex : Nat := 0
theorem q11EdgeS001G026082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G026082P07AtanArgument = q11EdgeS001G026082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G026082P07AtanArgument = N3.frac (798798006532409519107) (73064077331250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73064077331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73064077331249999999 rfl
  have hInt5 : (0 : Int) * 73064077331250000000 ≤ (798798006532409519107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798798006532409519107 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G026082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G026082P07AtanMagnitude = N3.frac (798798006532409519107) (73064077331250000000) := rfl
  have hInt8 : (73064077331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73064077331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (798798006532409519107 : Int) * 73064077331250000000 = (798798006532409519107 : Int) * 73064077331250000000 := rfl
  have hBridge11 : q11EdgeS001G026082P07AtanArgument = q11EdgeS001G026082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G026082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G026082P07AtanMagnitude = q11EdgeS001G026082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G026082P07AtanMagnitude = N3.frac (798798006532409519107) (73064077331250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (73064077331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73064077331249999999 rfl
  have hInt5 : (1 : Int) * 73064077331250000000 < (798798006532409519107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725733929201159519106 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G026082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (73064077331250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (798798006532409519107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (798798006532409519107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 73064077331250000000 * (798798006532409519107 : Int) = (73064077331250000000 : Int) * 1 * (798798006532409519107 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G026082P07AtanMagnitude) = N3.frac (73064077331250000000) (798798006532409519107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G026082P07AtanReduced = N3.frac (73064077331250000000) (798798006532409519107) := rfl
  have hInt14 : (798798006532409519107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (798798006532409519107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (73064077331250000000 : Int) * 798798006532409519107 = (73064077331250000000 : Int) * 798798006532409519107 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G026082P07AtanMagnitude) = q11EdgeS001G026082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G026082P07AtanIndex_exact : atIdx q11EdgeS001G026082P07AtanReduced = q11EdgeS001G026082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G026082P07AtanReduced = N3.frac (73064077331250000000) (798798006532409519107) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (798798006532409519107 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 798798006532409519106 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (73064077331250000000 : Int) * 8 < (1 : Int) * 798798006532409519107 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 214285387882409519106 rfl
  have hBridge13 : q11EdgeS001G026082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G026082P07AtanIndex]
theorem q11EdgeS001G026082P07AtanRatio_exact : (q11EdgeS001G026082P07AtanReduced - (q11EdgeS001G026082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G026082P07AtanReduced * ((q11EdgeS001G026082P07AtanIndex : Rat) / 4)) = q11EdgeS001G026082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G026082P07AtanReduced = N3.frac (73064077331250000000) (798798006532409519107) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G026082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G026082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G026082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G026082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (798798006532409519107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (798798006532409519107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((73064077331250000000 : Int) * 1 - (0 : Int) * 798798006532409519107) * (798798006532409519107 : Int) = (73064077331250000000 : Int) * 798798006532409519107 * 1 := rfl
  have hBridge16 : (q11EdgeS001G026082P07AtanReduced - ((q11EdgeS001G026082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (73064077331250000000) (798798006532409519107) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (798798006532409519107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (73064077331250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 798798006532409519107 * 1 := rfl
  have hBridge22 : (q11EdgeS001G026082P07AtanReduced * ((q11EdgeS001G026082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G026082P07AtanReduced * ((q11EdgeS001G026082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (798798006532409519107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (798798006532409519107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (73064077331250000000 : Int) * 1 * (798798006532409519107 : Int) = (73064077331250000000 : Int) * 798798006532409519107 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P07AtanReduced - ((q11EdgeS001G026082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P07AtanReduced * ((q11EdgeS001G026082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73064077331250000000) (798798006532409519107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G026082P07AtanRatio = N3.frac (73064077331250000000) (798798006532409519107) := rfl
  have hInt35 : (798798006532409519107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (798798006532409519107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (73064077331250000000 : Int) * 798798006532409519107 = (73064077331250000000 : Int) * 798798006532409519107 := rfl
  have hBridge38 : ((q11EdgeS001G026082P07AtanReduced - ((q11EdgeS001G026082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G026082P07AtanReduced * ((q11EdgeS001G026082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G026082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G026082P07AtanDown_exact : rdn q11EdgeS001G026082P07AtanRatio = q11EdgeS001G026082P07AtanDown := by
  have hBridge1 : q11EdgeS001G026082P07AtanRatio = N3.frac (73064077331250000000) (798798006532409519107) := rfl
  have hInt2 : 0 < (798798006532409519107 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (100569608263 : Int) * 798798006532409519107 ≤ (73064077331250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 204489102716796418859 rfl
  have hInt4 : (73064077331250000000 : Int) * 1099511627776 < ((100569608263 : Int)+1) * 798798006532409519107 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594308903815613100247 rfl
  have hBridge5 : (rdn q11EdgeS001G026082P07AtanRatio) = N3.frac (100569608263) 1099511627776 := root129_rdn_cert (100569608263 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100569608263 : Int) * 1099511627776 = (100569608263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G026082P07AtanRatio) = q11EdgeS001G026082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G026082P07AtanUp_exact : rup q11EdgeS001G026082P07AtanRatio = q11EdgeS001G026082P07AtanUp := by
  have hBridge1 : q11EdgeS001G026082P07AtanRatio = N3.frac (73064077331250000000) (798798006532409519107) := rfl
  have hInt2 : 0 < (798798006532409519107 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((100569608264 : Int)-1) * 798798006532409519107 < (73064077331250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 204489102716796418858 rfl
  have hInt4 : (73064077331250000000 : Int) * 1099511627776 ≤ (100569608264 : Int) * 798798006532409519107 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 594308903815613100248 rfl
  have hBridge5 : (rup q11EdgeS001G026082P07AtanRatio) = N3.frac (100569608264) 1099511627776 := root129_rup_cert (100569608264 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G026082P07AtanUp = N3.frac (12571201033) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (100569608264 : Int) * 137438953472 = (12571201033 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G026082P07AtanRatio) = q11EdgeS001G026082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G026082P07AtanH0 : Rat := ((8922667837246657106950341428796595594618547221228381014003244288941070956224525566698781958074776176938124221867424355565813 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G026082P07AtanH1 : Rat := ((2454754419049312539312103571024153183439297798121645092008387688238027630061400828960863279999433083 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G026082P07AtanH2 : Rat := ((1217155219490335366131345552145138299200549969455080492377024690248825461013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G026082P07AtanH3 : Rat := ((143753599126835952777815630904700375731517848819679 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G026082P07AtanH4 : Rat := ((13207155800805361420873415 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G026082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G026082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G026082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G026082P07AtanP1 : Rat := ((10114246106173277877169 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G026082P07AtanP2 : Rat := ((102297974296241313424855034330544195051454561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G026082P07AtanP3 : Rat := ((1034666888195172770568407176118218203010438078405241387055742817809 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G026082P07AtanP4 : Rat := ((10464875545114448444682258291113430532432031575868717984393369408434185892294361847702721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G026082P07AtanP5 : Rat := ((105844326733761768925260500643825064610353266935944196279107314530844203741751085779547706015691897974265076849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G026082P07AtanP6 : Rat := ((1070535569527482150330796098433557602852352102355128420883085252583597788675921619764901114849125403997322624815522183903287367560481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G026082P07AtanH6_exact : hsum (-q11EdgeS001G026082P07AtanDown ^ 2) 6 0 = q11EdgeS001G026082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100569608263 : Int) * (100569608263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10114246106173277877169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07AtanDown ^ 2) = (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) := pow_two q11EdgeS001G026082P07AtanDown
  have hBridge8 : (q11EdgeS001G026082P07AtanDown ^ 2) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P07AtanDown ^ 2)) = N3.frac (-10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G026082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G026082P07AtanH5_exact : hsum (-q11EdgeS001G026082P07AtanDown ^ 2) 5 1 = q11EdgeS001G026082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100569608263 : Int) * (100569608263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10114246106173277877169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07AtanDown ^ 2) = (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) := pow_two q11EdgeS001G026082P07AtanDown
  have hBridge8 : (q11EdgeS001G026082P07AtanDown ^ 2) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P07AtanDown ^ 2)) = N3.frac (-10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10114246106173277877169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH6)) = q11EdgeS001G026082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P07AtanDown ^ 2) 5 0 q11EdgeS001G026082P07AtanH6 q11EdgeS001G026082P07AtanH5 q11EdgeS001G026082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0631e75e754776e5 : q11EdgeS001G026082P07AtanH4 = N3.frac (13207155800805361420873415) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P07AtanH4_exact : hsum (-q11EdgeS001G026082P07AtanDown ^ 2) 4 2 = q11EdgeS001G026082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100569608263 : Int) * (100569608263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10114246106173277877169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07AtanDown ^ 2) = (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) := pow_two q11EdgeS001G026082P07AtanDown
  have hBridge8 : (q11EdgeS001G026082P07AtanDown ^ 2) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P07AtanDown ^ 2)) = N3.frac (-10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P07AtanH4 = N3.frac (13207155800805361420873415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0631e75e754776e5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10114246106173277877169 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10114246106173277877169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH5) = N3.frac (-10114246106173277877169) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10114246106173277877169 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13207155800805361420873415 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH5)) = N3.frac (13207155800805361420873415) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13207155800805361420873415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13207155800805361420873415 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH5)) = q11EdgeS001G026082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P07AtanDown ^ 2) 4 1 q11EdgeS001G026082P07AtanH5 q11EdgeS001G026082P07AtanH4 q11EdgeS001G026082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a997ee8b21700acd : q11EdgeS001G026082P07AtanH3 = N3.frac (143753599126835952777815630904700375731517848819679) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P07AtanH3_exact : hsum (-q11EdgeS001G026082P07AtanDown ^ 2) 3 3 = q11EdgeS001G026082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100569608263 : Int) * (100569608263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10114246106173277877169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07AtanDown ^ 2) = (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) := pow_two q11EdgeS001G026082P07AtanDown
  have hBridge8 : (q11EdgeS001G026082P07AtanDown ^ 2) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P07AtanDown ^ 2)) = N3.frac (-10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P07AtanH3 = N3.frac (143753599126835952777815630904700375731517848819679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a997ee8b21700acd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P07AtanH4 = N3.frac (13207155800805361420873415) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0631e75e754776e5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10114246106173277877169 : Int) * (13207155800805361420873415 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-133580424131919446335595362030234744917067562135 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH4) = N3.frac (-133580424131919446335595362030234744917067562135) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-133580424131919446335595362030234744917067562135 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143753599126835952777815630904700375731517848819679 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH4)) = N3.frac (143753599126835952777815630904700375731517848819679) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143753599126835952777815630904700375731517848819679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143753599126835952777815630904700375731517848819679 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH4)) = q11EdgeS001G026082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P07AtanDown ^ 2) 3 2 q11EdgeS001G026082P07AtanH4 q11EdgeS001G026082P07AtanH3 q11EdgeS001G026082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b46e25cb81c17487 : q11EdgeS001G026082P07AtanH2 = N3.frac (1217155219490335366131345552145138299200549969455080492377024690248825461013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P07AtanH2_exact : hsum (-q11EdgeS001G026082P07AtanDown ^ 2) 2 4 = q11EdgeS001G026082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100569608263 : Int) * (100569608263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10114246106173277877169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07AtanDown ^ 2) = (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) := pow_two q11EdgeS001G026082P07AtanDown
  have hBridge8 : (q11EdgeS001G026082P07AtanDown ^ 2) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P07AtanDown ^ 2)) = N3.frac (-10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P07AtanH2 = N3.frac (1217155219490335366131345552145138299200549969455080492377024690248825461013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b46e25cb81c17487
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P07AtanH3 = N3.frac (143753599126835952777815630904700375731517848819679) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a997ee8b21700acd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-10114246106173277877169 : Int) * (143753599126835952777815630904700375731517848819679 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1453959280216994853975923173940846453579274215944689120249681449392008751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH3) = N3.frac (-1453959280216994853975923173940846453579274215944689120249681449392008751) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1453959280216994853975923173940846453579274215944689120249681449392008751 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217155219490335366131345552145138299200549969455080492377024690248825461013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH3)) = N3.frac (1217155219490335366131345552145138299200549969455080492377024690248825461013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217155219490335366131345552145138299200549969455080492377024690248825461013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217155219490335366131345552145138299200549969455080492377024690248825461013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH3)) = q11EdgeS001G026082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P07AtanDown ^ 2) 2 3 q11EdgeS001G026082P07AtanH3 q11EdgeS001G026082P07AtanH2 q11EdgeS001G026082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bd742646415619e8 : q11EdgeS001G026082P07AtanH1 = N3.frac (2454754419049312539312103571024153183439297798121645092008387688238027630061400828960863279999433083) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P07AtanH1_exact : hsum (-q11EdgeS001G026082P07AtanDown ^ 2) 1 5 = q11EdgeS001G026082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100569608263 : Int) * (100569608263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10114246106173277877169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07AtanDown ^ 2) = (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) := pow_two q11EdgeS001G026082P07AtanDown
  have hBridge8 : (q11EdgeS001G026082P07AtanDown ^ 2) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P07AtanDown ^ 2)) = N3.frac (-10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P07AtanH1 = N3.frac (2454754419049312539312103571024153183439297798121645092008387688238027630061400828960863279999433083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd742646415619e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P07AtanH2 = N3.frac (1217155219490335366131345552145138299200549969455080492377024690248825461013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b46e25cb81c17487
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10114246106173277877169 : Int) * (1217155219490335366131345552145138299200549969455080492377024690248825461013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-12310607439338605854146499601679508926825925200288857280445368796636153215239006315657930412312197 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH2) = N3.frac (-12310607439338605854146499601679508926825925200288857280445368796636153215239006315657930412312197) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-12310607439338605854146499601679508926825925200288857280445368796636153215239006315657930412312197 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2454754419049312539312103571024153183439297798121645092008387688238027630061400828960863279999433083 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH2)) = N3.frac (2454754419049312539312103571024153183439297798121645092008387688238027630061400828960863279999433083) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2454754419049312539312103571024153183439297798121645092008387688238027630061400828960863279999433083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2454754419049312539312103571024153183439297798121645092008387688238027630061400828960863279999433083 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH2)) = q11EdgeS001G026082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P07AtanDown ^ 2) 1 4 q11EdgeS001G026082P07AtanH2 q11EdgeS001G026082P07AtanH1 q11EdgeS001G026082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_55bcb667b6d2eb35 : q11EdgeS001G026082P07AtanH0 = N3.frac (8922667837246657106950341428796595594618547221228381014003244288941070956224525566698781958074776176938124221867424355565813) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P07AtanH0_exact : hsum (-q11EdgeS001G026082P07AtanDown ^ 2) 0 6 = q11EdgeS001G026082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (100569608263 : Int) * (100569608263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10114246106173277877169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G026082P07AtanDown ^ 2) = (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) := pow_two q11EdgeS001G026082P07AtanDown
  have hBridge8 : (q11EdgeS001G026082P07AtanDown ^ 2) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G026082P07AtanDown ^ 2)) = N3.frac (-10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G026082P07AtanH0 = N3.frac (8922667837246657106950341428796595594618547221228381014003244288941070956224525566698781958074776176938124221867424355565813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_55bcb667b6d2eb35
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G026082P07AtanH1 = N3.frac (2454754419049312539312103571024153183439297798121645092008387688238027630061400828960863279999433083) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bd742646415619e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-10114246106173277877169 : Int) * (2454754419049312539312103571024153183439297798121645092008387688238027630061400828960863279999433083 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-24827990324481156207418502193840549933883350924878457954990381472273054063829172692939191040901408987280269018145708982027 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH1) = N3.frac (-24827990324481156207418502193840549933883350924878457954990381472273054063829172692939191040901408987280269018145708982027) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-24827990324481156207418502193840549933883350924878457954990381472273054063829172692939191040901408987280269018145708982027 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8922667837246657106950341428796595594618547221228381014003244288941070956224525566698781958074776176938124221867424355565813 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH1)) = N3.frac (8922667837246657106950341428796595594618547221228381014003244288941070956224525566698781958074776176938124221867424355565813) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8922667837246657106950341428796595594618547221228381014003244288941070956224525566698781958074776176938124221867424355565813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8922667837246657106950341428796595594618547221228381014003244288941070956224525566698781958074776176938124221867424355565813 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G026082P07AtanDown ^ 2)) * q11EdgeS001G026082P07AtanH1)) = q11EdgeS001G026082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G026082P07AtanDown ^ 2) 0 5 q11EdgeS001G026082P07AtanH1 q11EdgeS001G026082P07AtanH0 q11EdgeS001G026082P07AtanH1_exact hBridge33
theorem q11EdgeS001G026082P07AtanP0_exact : (q11EdgeS001G026082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G026082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G026082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G026082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8d5ca72937684951 : q11EdgeS001G026082P07AtanP1 = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P07AtanP1_exact : (q11EdgeS001G026082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G026082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G026082P07AtanP1 = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d5ca72937684951
  have hBridge2 : q11EdgeS001G026082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100569608263 : Int) * (100569608263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10114246106173277877169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P07AtanDown ^ 2) = (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) := pow_two q11EdgeS001G026082P07AtanDown
  have hBridge10 : (q11EdgeS001G026082P07AtanDown ^ 2) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10114246106173277877169 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10114246106173277877169 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P07AtanP0 * (q11EdgeS001G026082P07AtanDown ^ 2)) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10114246106173277877169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10114246106173277877169 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P07AtanP0 * (q11EdgeS001G026082P07AtanDown ^ 2)) = q11EdgeS001G026082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P07AtanDown ^ 2) 0 q11EdgeS001G026082P07AtanP0 q11EdgeS001G026082P07AtanP1 q11EdgeS001G026082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_fa25c027d128c9da : q11EdgeS001G026082P07AtanP2 = N3.frac (102297974296241313424855034330544195051454561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P07AtanP2_exact : (q11EdgeS001G026082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G026082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G026082P07AtanP2 = N3.frac (102297974296241313424855034330544195051454561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa25c027d128c9da
  have hBridge2 : q11EdgeS001G026082P07AtanP1 = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8d5ca72937684951
  have hBridge3 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100569608263 : Int) * (100569608263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10114246106173277877169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P07AtanDown ^ 2) = (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) := pow_two q11EdgeS001G026082P07AtanDown
  have hBridge10 : (q11EdgeS001G026082P07AtanDown ^ 2) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10114246106173277877169 : Int) * (10114246106173277877169 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (102297974296241313424855034330544195051454561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P07AtanP1 * (q11EdgeS001G026082P07AtanDown ^ 2)) = N3.frac (102297974296241313424855034330544195051454561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102297974296241313424855034330544195051454561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (102297974296241313424855034330544195051454561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P07AtanP1 * (q11EdgeS001G026082P07AtanDown ^ 2)) = q11EdgeS001G026082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P07AtanDown ^ 2) 1 q11EdgeS001G026082P07AtanP1 q11EdgeS001G026082P07AtanP2 q11EdgeS001G026082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_501491cbb07bb38f : q11EdgeS001G026082P07AtanP3 = N3.frac (1034666888195172770568407176118218203010438078405241387055742817809) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P07AtanP3_exact : (q11EdgeS001G026082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G026082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G026082P07AtanP3 = N3.frac (1034666888195172770568407176118218203010438078405241387055742817809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_501491cbb07bb38f
  have hBridge2 : q11EdgeS001G026082P07AtanP2 = N3.frac (102297974296241313424855034330544195051454561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fa25c027d128c9da
  have hBridge3 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100569608263 : Int) * (100569608263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10114246106173277877169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P07AtanDown ^ 2) = (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) := pow_two q11EdgeS001G026082P07AtanDown
  have hBridge10 : (q11EdgeS001G026082P07AtanDown ^ 2) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102297974296241313424855034330544195051454561 : Int) * (10114246106173277877169 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1034666888195172770568407176118218203010438078405241387055742817809 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P07AtanP2 * (q11EdgeS001G026082P07AtanDown ^ 2)) = N3.frac (1034666888195172770568407176118218203010438078405241387055742817809) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1034666888195172770568407176118218203010438078405241387055742817809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1034666888195172770568407176118218203010438078405241387055742817809 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P07AtanP2 * (q11EdgeS001G026082P07AtanDown ^ 2)) = q11EdgeS001G026082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P07AtanDown ^ 2) 2 q11EdgeS001G026082P07AtanP2 q11EdgeS001G026082P07AtanP3 q11EdgeS001G026082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_42fb470afd4e6880 : q11EdgeS001G026082P07AtanP4 = N3.frac (10464875545114448444682258291113430532432031575868717984393369408434185892294361847702721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P07AtanP4_exact : (q11EdgeS001G026082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G026082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G026082P07AtanP4 = N3.frac (10464875545114448444682258291113430532432031575868717984393369408434185892294361847702721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42fb470afd4e6880
  have hBridge2 : q11EdgeS001G026082P07AtanP3 = N3.frac (1034666888195172770568407176118218203010438078405241387055742817809) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_501491cbb07bb38f
  have hBridge3 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100569608263 : Int) * (100569608263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10114246106173277877169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P07AtanDown ^ 2) = (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) := pow_two q11EdgeS001G026082P07AtanDown
  have hBridge10 : (q11EdgeS001G026082P07AtanDown ^ 2) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1034666888195172770568407176118218203010438078405241387055742817809 : Int) * (10114246106173277877169 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10464875545114448444682258291113430532432031575868717984393369408434185892294361847702721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P07AtanP3 * (q11EdgeS001G026082P07AtanDown ^ 2)) = N3.frac (10464875545114448444682258291113430532432031575868717984393369408434185892294361847702721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10464875545114448444682258291113430532432031575868717984393369408434185892294361847702721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10464875545114448444682258291113430532432031575868717984393369408434185892294361847702721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P07AtanP3 * (q11EdgeS001G026082P07AtanDown ^ 2)) = q11EdgeS001G026082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P07AtanDown ^ 2) 3 q11EdgeS001G026082P07AtanP3 q11EdgeS001G026082P07AtanP4 q11EdgeS001G026082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_58833ffa324347b6 : q11EdgeS001G026082P07AtanP5 = N3.frac (105844326733761768925260500643825064610353266935944196279107314530844203741751085779547706015691897974265076849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P07AtanP5_exact : (q11EdgeS001G026082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G026082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G026082P07AtanP5 = N3.frac (105844326733761768925260500643825064610353266935944196279107314530844203741751085779547706015691897974265076849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_58833ffa324347b6
  have hBridge2 : q11EdgeS001G026082P07AtanP4 = N3.frac (10464875545114448444682258291113430532432031575868717984393369408434185892294361847702721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_42fb470afd4e6880
  have hBridge3 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100569608263 : Int) * (100569608263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10114246106173277877169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P07AtanDown ^ 2) = (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) := pow_two q11EdgeS001G026082P07AtanDown
  have hBridge10 : (q11EdgeS001G026082P07AtanDown ^ 2) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10464875545114448444682258291113430532432031575868717984393369408434185892294361847702721 : Int) * (10114246106173277877169 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (105844326733761768925260500643825064610353266935944196279107314530844203741751085779547706015691897974265076849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P07AtanP4 * (q11EdgeS001G026082P07AtanDown ^ 2)) = N3.frac (105844326733761768925260500643825064610353266935944196279107314530844203741751085779547706015691897974265076849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (105844326733761768925260500643825064610353266935944196279107314530844203741751085779547706015691897974265076849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (105844326733761768925260500643825064610353266935944196279107314530844203741751085779547706015691897974265076849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P07AtanP4 * (q11EdgeS001G026082P07AtanDown ^ 2)) = q11EdgeS001G026082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P07AtanDown ^ 2) 4 q11EdgeS001G026082P07AtanP4 q11EdgeS001G026082P07AtanP5 q11EdgeS001G026082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b9a622a3c954924d : q11EdgeS001G026082P07AtanP6 = N3.frac (1070535569527482150330796098433557602852352102355128420883085252583597788675921619764901114849125403997322624815522183903287367560481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P07AtanP6_exact : (q11EdgeS001G026082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G026082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G026082P07AtanP6 = N3.frac (1070535569527482150330796098433557602852352102355128420883085252583597788675921619764901114849125403997322624815522183903287367560481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b9a622a3c954924d
  have hBridge2 : q11EdgeS001G026082P07AtanP5 = N3.frac (105844326733761768925260500643825064610353266935944196279107314530844203741751085779547706015691897974265076849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_58833ffa324347b6
  have hBridge3 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (100569608263 : Int) * (100569608263 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10114246106173277877169 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G026082P07AtanDown ^ 2) = (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanDown) := pow_two q11EdgeS001G026082P07AtanDown
  have hBridge10 : (q11EdgeS001G026082P07AtanDown ^ 2) = N3.frac (10114246106173277877169) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (105844326733761768925260500643825064610353266935944196279107314530844203741751085779547706015691897974265076849 : Int) * (10114246106173277877169 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1070535569527482150330796098433557602852352102355128420883085252583597788675921619764901114849125403997322624815522183903287367560481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G026082P07AtanP5 * (q11EdgeS001G026082P07AtanDown ^ 2)) = N3.frac (1070535569527482150330796098433557602852352102355128420883085252583597788675921619764901114849125403997322624815522183903287367560481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1070535569527482150330796098433557602852352102355128420883085252583597788675921619764901114849125403997322624815522183903287367560481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1070535569527482150330796098433557602852352102355128420883085252583597788675921619764901114849125403997322624815522183903287367560481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G026082P07AtanP5 * (q11EdgeS001G026082P07AtanDown ^ 2)) = q11EdgeS001G026082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G026082P07AtanDown ^ 2) 5 q11EdgeS001G026082P07AtanP5 q11EdgeS001G026082P07AtanP6 q11EdgeS001G026082P07AtanP5_exact hBridge19
def q11EdgeS001G026082P07AtanSeries : QI := ⟨((14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977 : Rat) / (45045 * 2 ^ 520)), ((14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G026082P07AtanShifted : QI := ⟨((14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977 : Rat) / (45045 * 2 ^ 520)), ((14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G026082P07AtanPositive : QI := ⟨((4363285563622101697123232779368040431406390063073414171372241953977392316635577265141762391418916509038843984694196951085973794377904913227886967254055068225084332121478030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4363285563624798025690509899440778159153507283270978133931863127196322938440602724023175922097234079782157936022064147923874847109160058975723555464683192905318354123906718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G026082P07AtanValue : QI := ⟨((813409141923 : Rat) / 549755813888), ((203352285481 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_c2c6f2a5fbdf960b : q11EdgeS001G026082P07AtanSeries.lo = N3.frac (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_33fe525b61fe28bd : q11EdgeS001G026082P07AtanSeries.hi = N3.frac (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P07AtanSeries_exact : atser q11EdgeS001G026082P07AtanRatio = q11EdgeS001G026082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G026082P07AtanRatio q11EdgeS001G026082P07AtanDown q11EdgeS001G026082P07AtanUp q11EdgeS001G026082P07AtanH0 q11EdgeS001G026082P07AtanP6 q11EdgeS001G026082P07AtanSeries
    q11EdgeS001G026082P07AtanDown_exact q11EdgeS001G026082P07AtanUp_exact q11EdgeS001G026082P07AtanH0_exact q11EdgeS001G026082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P07AtanDown = N3.frac (100569608263) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G026082P07AtanUp = N3.frac (12571201033) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G026082P07AtanH0 = N3.frac (8922667837246657106950341428796595594618547221228381014003244288941070956224525566698781958074776176938124221867424355565813) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_55bcb667b6d2eb35
  have hBridge7 : q11EdgeS001G026082P07AtanP6 = N3.frac (1070535569527482150330796098433557602852352102355128420883085252583597788675921619764901114849125403997322624815522183903287367560481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b9a622a3c954924d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (100569608263 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 100569608263 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G026082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (100569608263 : Int) * (8922667837246657106950341428796595594618547221228381014003244288941070956224525566698781958074776176938124221867424355565813 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (897349209052765745752280732088173326458818844953105476236012995549895489159187357715924579642832329776071927783238565760039037125112819 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanH0) = N3.frac (897349209052765745752280732088173326458818844953105476236012995549895489159187357715924579642832329776071927783238565760039037125112819) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (100569608263 : Int) * (1070535569527482150330796098433557602852352102355128420883085252583597788675921619764901114849125403997322624815522183903287367560481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (107663342858986479871493039484391676052306382361999744997269672375164838266290494760248543277308514228172350678523988676939854833474068129854503 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanP6) = N3.frac (107663342858986479871493039484391676052306382361999744997269672375164838266290494760248543277308514228172350678523988676939854833474068129854503) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (107663342858986479871493039484391676052306382361999744997269672375164838266290494760248543277308514228172350678523988676939854833474068129854503 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (107663342858986479871493039484391676052306382361999744997269672375164838266290494760248543277308514228172350678523988676939854833474068129854503 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanP6) / (13 : Rat)) = N3.frac (107663342858986479871493039484391676052306382361999744997269672375164838266290494760248543277308514228172350678523988676939854833474068129854503) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((897349209052765745752280732088173326458818844953105476236012995549895489159187357715924579642832329776071927783238565760039037125112819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (107663342858986479871493039484391676052306382361999744997269672375164838266290494760248543277308514228172350678523988676939854833474068129854503 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanH0) - ((q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanP6) / (13 : Rat))) = N3.frac (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((897349209052765745752280732088173326458818844953105476236012995549895489159187357715924579642832329776071927783238565760039037125112819 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (107663342858986479871493039484391676052306382361999744997269672375164838266290494760248543277308514228172350678523988676939854833474068129854503 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14102772164450875666849824906332178306396992907908975712260049827550305034994099012217647492571161737216697894399240550034338466290413848029278678481457234764767 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanH0) + ((q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanP6) / (13 : Rat))) = N3.frac (14102772164450875666849824906332178306396992907908975712260049827550305034994099012217647492571161737216697894399240550034338466290413848029278678481457234764767) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((12571201033 : Int) * 1099511627776 - (100569608263 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G026082P07AtanUp - q11EdgeS001G026082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((14102772164450875666849824906332178306396992907908975712260049827550305034994099012217647492571161737216697894399240550034338466290413848029278678481457234764767 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanH0) + ((q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P07AtanUp - q11EdgeS001G026082P07AtanDown)) = N3.frac (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G026082P07AtanSeries.lo = N3.frac (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2c6f2a5fbdf960b
  have hBridge52 : q11EdgeS001G026082P07AtanSeries.hi = N3.frac (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33fe525b61fe28bd
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanH0) - ((q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanP6) / (13 : Rat))) = q11EdgeS001G026082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanH0) + ((q11EdgeS001G026082P07AtanDown * q11EdgeS001G026082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G026082P07AtanUp - q11EdgeS001G026082P07AtanDown)) = q11EdgeS001G026082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_97683d10729ea390 : q11EdgeS001G026082P07AtanShifted.lo = N3.frac (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3bc4fd50e4ce464e : q11EdgeS001G026082P07AtanShifted.hi = N3.frac (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P07AtanShifted_exact : atanS q11EdgeS001G026082P07AtanReduced = q11EdgeS001G026082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G026082P07AtanReduced q11EdgeS001G026082P07AtanRatio q11EdgeS001G026082P07AtanIndex q11EdgeS001G026082P07AtanSeries q11EdgeS001G026082P07AtanShifted
    q11EdgeS001G026082P07AtanIndex_exact q11EdgeS001G026082P07AtanRatio_exact q11EdgeS001G026082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P07AtanSeries.lo = N3.frac (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c2c6f2a5fbdf960b
  have hBridge5 : q11EdgeS001G026082P07AtanSeries.hi = N3.frac (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_33fe525b61fe28bd
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G026082P07AtanSeries.lo) = N3.frac (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G026082P07AtanSeries.hi) = N3.frac (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G026082P07AtanShifted.lo = N3.frac (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97683d10729ea390
  have hBridge17 : q11EdgeS001G026082P07AtanShifted.hi = N3.frac (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bc4fd50e4ce464e
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G026082P07AtanSeries.lo) = q11EdgeS001G026082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G026082P07AtanSeries.hi) = q11EdgeS001G026082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G026082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a9ef1d09b559e06c : q11EdgeS001G026082P07AtanPositive.lo = N3.frac (4363285563622101697123232779368040431406390063073414171372241953977392316635577265141762391418916509038843984694196951085973794377904913227886967254055068225084332121478030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a76a4f87ded05fec : q11EdgeS001G026082P07AtanPositive.hi = N3.frac (4363285563624798025690509899440778159153507283270978133931863127196322938440602724023175922097234079782157936022064147923874847109160058975723555464683192905318354123906718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G026082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G026082P07AtanPositive_exact : atanP q11EdgeS001G026082P07AtanMagnitude = q11EdgeS001G026082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G026082P07AtanMagnitude q11EdgeS001G026082P07AtanReduced q11EdgeS001G026082P07AtanShifted q11EdgeS001G026082P07AtanPositive
    q11EdgeS001G026082P07AtanReduced_exact q11EdgeS001G026082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P07AtanMagnitude = N3.frac (798798006532409519107) (73064077331250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73064077331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73064077331249999999 rfl
  have hInt7 : (1 : Int) * 73064077331250000000 < (798798006532409519107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 725733929201159519106 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G026082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G026082P07AtanShifted.lo = N3.frac (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_97683d10729ea390
  have hBridge24 : q11EdgeS001G026082P07AtanShifted.hi = N3.frac (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bc4fd50e4ce464e
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14102772164591494830298808776394762353613026084151421315596393453040755760240423882192783834929480925629192890240134954146702227618739302093752219293079075742687 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4363285563622101697123232779368040431406390063073414171372241953977392316635577265141762391418916509038843984694196951085973794377904913227886967254055068225084332121478030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P07AtanShifted.hi) = N3.frac (4363285563622101697123232779368040431406390063073414171372241953977392316635577265141762391418916509038843984694196951085973794377904913227886967254055068225084332121478030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (14102772164450129559883812130026668859633366073593933229030281169317473956164539119888462099442473214811786146395639315644136295048882654835282703189317343058977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4363285563624798025690509899440778159153507283270978133931863127196322938440602724023175922097234079782157936022064147923874847109160058975723555464683192905318354123906718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P07AtanShifted.lo) = N3.frac (4363285563624798025690509899440778159153507283270978133931863127196322938440602724023175922097234079782157936022064147923874847109160058975723555464683192905318354123906718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G026082P07AtanPositive.lo = N3.frac (4363285563622101697123232779368040431406390063073414171372241953977392316635577265141762391418916509038843984694196951085973794377904913227886967254055068225084332121478030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9ef1d09b559e06c
  have hBridge46 : q11EdgeS001G026082P07AtanPositive.hi = N3.frac (4363285563624798025690509899440778159153507283270978133931863127196322938440602724023175922097234079782157936022064147923874847109160058975723555464683192905318354123906718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a76a4f87ded05fec
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4363285563622101697123232779368040431406390063073414171372241953977392316635577265141762391418916509038843984694196951085973794377904913227886967254055068225084332121478030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4363285563622101697123232779368040431406390063073414171372241953977392316635577265141762391418916509038843984694196951085973794377904913227886967254055068225084332121478030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G026082P07AtanShifted.hi) = q11EdgeS001G026082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4363285563624798025690509899440778159153507283270978133931863127196322938440602724023175922097234079782157936022064147923874847109160058975723555464683192905318354123906718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4363285563624798025690509899440778159153507283270978133931863127196322938440602724023175922097234079782157936022064147923874847109160058975723555464683192905318354123906718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G026082P07AtanShifted.lo) = q11EdgeS001G026082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G026082P07AtanValue_exact : atanI q11EdgeS001G026082P07AtanArgument = q11EdgeS001G026082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G026082P07AtanArgument q11EdgeS001G026082P07AtanMagnitude q11EdgeS001G026082P07AtanPositive q11EdgeS001G026082P07AtanValue
    q11EdgeS001G026082P07AtanMagnitude_exact q11EdgeS001G026082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P07AtanArgument = N3.frac (798798006532409519107) (73064077331250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (73064077331250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73064077331249999999 rfl
  have hInt7 : (0 : Int) * 73064077331250000000 ≤ (798798006532409519107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798798006532409519107 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G026082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G026082P07AtanPositive.lo = N3.frac (4363285563622101697123232779368040431406390063073414171372241953977392316635577265141762391418916509038843984694196951085973794377904913227886967254055068225084332121478030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a9ef1d09b559e06c
  have hBridge10 : q11EdgeS001G026082P07AtanPositive.hi = N3.frac (4363285563624798025690509899440778159153507283270978133931863127196322938440602724023175922097234079782157936022064147923874847109160058975723555464683192905318354123906718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a76a4f87ded05fec
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1626818283846 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4363285563622101697123232779368040431406390063073414171372241953977392316635577265141762391418916509038843984694196951085973794377904913227886967254055068225084332121478030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1978360720494122705763536828283551161512428403408713556953466381437892630950048126309794413784624601858183360012014647870751013696803535867757614155304679360112748749737951232 rfl
  have hInt13 : (4363285563622101697123232779368040431406390063073414171372241953977392316635577265141762391418916509038843984694196951085973794377904913227886967254055068225084332121478030557 : Int) * 1099511627776 < ((1626818283846 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 970636878159511504931345769588432914719544415871483511892030812079914306230923180184543612391782453319050453718504220101452812725384614733986056349964159039887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G026082P07AtanPositive.lo) = N3.frac (1626818283846) 1099511627776 := root129_rdn_cert (1626818283846 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1626818283848 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4363285563624798025690509899440778159153507283270978133931863127196322938440602724023175922097234079782157936022064147923874847109160058975723555464683192905318354123906718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1994007733866284714325916786371943156184232367934312103969234786775467285593424087723722024651374439794647811876282279664903160054547319183954454220424865465878453218101428223 rfl
  have hInt17 : (4363285563624798025690509899440778159153507283270978133931863127196322938440602724023175922097234079782157936022064147923874847109160058975723555464683192905318354123906718499 : Int) * 1099511627776 ≤ (1626818283848 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 954989864787349496368965811500040920047740451345884964876262406742339651587547218770616001525032615382586001854236588307300666367640831417789216284843972934121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G026082P07AtanPositive.hi) = N3.frac (1626818283848) 1099511627776 := root129_rup_cert (1626818283848 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G026082P07AtanValue.lo = N3.frac (813409141923) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G026082P07AtanValue.hi = N3.frac (203352285481) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1626818283846 : Int) * 549755813888 = (813409141923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G026082P07AtanPositive.lo) = q11EdgeS001G026082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1626818283848 : Int) * 137438953472 = (203352285481 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G026082P07AtanPositive.hi) = q11EdgeS001G026082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G026082P07 : EV := ⟨⟨((-865838471577 : Rat) / 1099511627776), ((-865838471575 : Rat) / 1099511627776)⟩, ⟨((542981907381 : Rat) / 2199023255552), ((542981907383 : Rat) / 2199023255552)⟩, ⟨((813409141923 : Rat) / 549755813888), ((203352285481 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G026082P07AtU_exact : edge q11EdgeS001G026082P07U q11EdgeS001G026082Y = q11EdgeS001G026082P07 := by
  refine q11Edge082_exact q11EdgeS001G026082P07U q11EdgeS001G026082Y q11EdgeS001G026082P07LogArgument q11EdgeS001G026082P07AtanArgument q11EdgeS001G026082P07LogValue q11EdgeS001G026082P07AtanValue q11EdgeS001G026082P07
    q11EdgeS001G026082P07LogArgument_exact q11EdgeS001G026082P07AtanArgument_exact q11EdgeS001G026082P07LogValue_exact q11EdgeS001G026082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G026082P07U = N3.frac (798798006532409519107) (626628758992777980625) := rfl
  have hBridge5 : q11EdgeS001G026082Y = N3.frac (116902523730000000) (1002606014388444769) := rfl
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
  have hInt17 : 0 < (626628758992777980625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626628758992777980624 rfl
  have hInt18 : (0 : Int) * 626628758992777980625 ≤ (798798006532409519107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 798798006532409519107 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G026082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1002606014388444769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1002606014388444768 rfl
  have hInt22 : (0 : Int) * 1002606014388444769 ≤ (116902523730000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 116902523730000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G026082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G026082P07LogValue.lo = N3.frac (542981907381) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G026082P07LogValue.hi = N3.frac (542981907383) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (542981907381 : Int) * (2199023255552 : Int) = (542981907381 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P07LogValue.lo) = N3.frac (542981907381) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (542981907383 : Int) * (2199023255552 : Int) = (542981907383 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P07LogValue.hi) = N3.frac (542981907383) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G026082P07AtanValue.lo = N3.frac (813409141923) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G026082P07AtanValue.hi = N3.frac (203352285481) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((542981907381 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1656041348171 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1656041348171) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (626628758992777980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1377971213622808231410327879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (798798006532409519107 : Int) * (-1656041348171 : Int) * (1377971213622808231410327879680000 : Int) = (-1322842527654238724827030064003297 : Int) * 626628758992777980625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P07LogValue.lo) - (1 : Rat))) = N3.frac (-1322842527654238724827030064003297) (1377971213622808231410327879680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (116902523730000000 : Int) * (813409141923 : Int) * (4306160042571275723157274624 : Int) = (742887355592597229162421875 : Int) * 1002606014388444769 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G026082Y * q11EdgeS001G026082P07AtanValue.lo) = N3.frac (742887355592597229162421875) (4306160042571275723157274624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1377971213622808231410327879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4306160042571275723157274624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1377971213622808231410327879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1322842527654238724827030064003297 : Int) * 4306160042571275723157274624 + (742887355592597229162421875 : Int) * 1377971213622808231410327879680000) * (1377971213622808231410327879680000 : Int) = (-1085118573864607611495055064003297 : Int) * 1377971213622808231410327879680000 * 4306160042571275723157274624 := rfl
  have hBridge57 : ((q11EdgeS001G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P07AtanValue.lo)) = N3.frac (-1085118573864607611495055064003297) (1377971213622808231410327879680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((542981907383 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1656041348169 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1656041348169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (626628758992777980625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377971213622808231410327879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (798798006532409519107 : Int) * (-1656041348169 : Int) * (1377971213622808231410327879680000 : Int) = (-1322842527652641128813965244965083 : Int) * 626628758992777980625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P07LogValue.hi) - (1 : Rat))) = N3.frac (-1322842527652641128813965244965083) (1377971213622808231410327879680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1002606014388444769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1076540010642818930789318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (116902523730000000 : Int) * (203352285481 : Int) * (1076540010642818930789318656 : Int) = (185721838898377632532265625 : Int) * 1002606014388444769 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G026082Y * q11EdgeS001G026082P07AtanValue.hi) = N3.frac (185721838898377632532265625) (1076540010642818930789318656) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377971213622808231410327879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1076540010642818930789318656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377971213622808231410327879680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1322842527652641128813965244965083 : Int) * 1076540010642818930789318656 + (185721838898377632532265625 : Int) * 1377971213622808231410327879680000) * (1377971213622808231410327879680000 : Int) = (-1085118573862717759172665244965083 : Int) * 1377971213622808231410327879680000 * 1076540010642818930789318656 := rfl
  have hBridge77 : ((q11EdgeS001G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P07AtanValue.hi)) = N3.frac (-1085118573862717759172665244965083) (1377971213622808231410327879680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1377971213622808231410327879680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-865838471577 : Int) * 1377971213622808231410327879680000 ≤ (-1085118573864607611495055064003297 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 429634120445412077545408354582528 rfl
  have hInt80 : (-1085118573864607611495055064003297 : Int) * 1099511627776 < ((-865838471577 : Int)+1) * 1377971213622808231410327879680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 948337093177396153864919525097471 rfl
  have hBridge81 : (rdn ((q11EdgeS001G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P07AtanValue.lo))) = N3.frac (-865838471577) 1099511627776 := root129_rdn_cert (-865838471577 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377971213622808231410327879680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-865838471575 : Int)-1) * 1377971213622808231410327879680000 < (-1085118573862717759172665244965083 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129577510069687707251830362734591 rfl
  have hInt84 : (-1085118573862717759172665244965083 : Int) * 1099511627776 ≤ (-865838471575 : Int) * 1377971213622808231410327879680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 248393703553120524158497516945408 rfl
  have hBridge85 : (rup ((q11EdgeS001G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P07AtanValue.hi))) = N3.frac (-865838471575) 1099511627776 := root129_rup_cert (-865838471575 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G026082P07.g.lo = N3.frac (-865838471577) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-865838471577 : Int) * 1099511627776 = (-865838471577 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P07AtanValue.lo))) = q11EdgeS001G026082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G026082P07.g.hi = N3.frac (-865838471575) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-865838471575 : Int) * 1099511627776 = (-865838471575 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G026082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G026082Y * q11EdgeS001G026082P07AtanValue.hi))) = q11EdgeS001G026082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G026082P07.l.lo = N3.frac (542981907381) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (542981907381 : Int) * 2199023255552 = (542981907381 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P07LogValue.lo) = q11EdgeS001G026082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G026082P07.l.hi = N3.frac (542981907383) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (542981907383 : Int) * 2199023255552 = (542981907383 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G026082P07LogValue.hi) = q11EdgeS001G026082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G026082P07.a.lo = N3.frac (813409141923) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (813409141923 : Int) * 549755813888 = (813409141923 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G026082P07AtanValue.lo = q11EdgeS001G026082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G026082P07.a.hi = N3.frac (203352285481) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (203352285481 : Int) * 137438953472 = (203352285481 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G026082P07AtanValue.hi = q11EdgeS001G026082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G026082P07_exact : edge (q11EdgeS001G026082X - pinnedEdge 7) q11EdgeS001G026082Y = q11EdgeS001G026082P07 := by
  rw [q11EdgeS001G026082P07U_exact]
  exact q11EdgeS001G026082P07AtU_exact

end Li2Lean.P0.Q11Data
end
