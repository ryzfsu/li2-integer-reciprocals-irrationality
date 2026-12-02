/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G013.Coordinates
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
def q11EdgeS002G013082P02U : Rat := ((148675361472649195949 : Rat) / 78528165991004005000)
def q11EdgeS002G013082P02LogArgument : Rat := ((22269538325696658908778450109236198010601 : Rat) / 6166672853910678022690587926040025000000)
def q11EdgeS002G013082P02AtanArgument : Rat := ((148675361472649195949 : Rat) / 12852051068750000000)
theorem q11EdgeS002G013082P02U_exact : q11EdgeS002G013082X - pinnedEdge 2 = q11EdgeS002G013082P02U := by
  have hBridge1 : q11EdgeS002G013082X = N3.frac (187939444468151198449) (78528165991004005000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187939444468151198449 : Int) * 32 - (16 : Int) * 78528165991004005000) * (78528165991004005000 : Int) = (148675361472649195949 : Int) * 78528165991004005000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G013082X - pinnedEdge 2) = N3.frac (148675361472649195949) (78528165991004005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G013082P02U = N3.frac (148675361472649195949) (78528165991004005000) := rfl
  have hInt9 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (148675361472649195949 : Int) * 78528165991004005000 = (148675361472649195949 : Int) * 78528165991004005000 := rfl
  have hBridge12 : (q11EdgeS002G013082X - pinnedEdge 2) = q11EdgeS002G013082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G013082P02LogArgument_exact : q11EdgeS002G013082P02U ^ 2 + q11EdgeS002G013082Y ^ 2 = q11EdgeS002G013082P02LogArgument := by
  have hBridge1 : q11EdgeS002G013082P02U = N3.frac (148675361472649195949) (78528165991004005000) := rfl
  have hInt2 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (148675361472649195949 : Int) * (148675361472649195949 : Int) * (6166672853910678022690587926040025000000 : Int) = (22104363109022900891551887609236198010601 : Int) * 78528165991004005000 * 78528165991004005000 := rfl
  have hBridge6 : (q11EdgeS002G013082P02U * q11EdgeS002G013082P02U) = N3.frac (22104363109022900891551887609236198010601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02U ^ 2) = (q11EdgeS002G013082P02U * q11EdgeS002G013082P02U) := pow_two q11EdgeS002G013082P02U
  have hBridge8 : (q11EdgeS002G013082P02U ^ 2) = N3.frac (22104363109022900891551887609236198010601) (6166672853910678022690587926040025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt10 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2570410213750000 : Int) * (2570410213750000 : Int) * (246666914156427120907623517041601 : Int) = (6607008666950320689062500000000 : Int) * 15705633198200801 * 15705633198200801 := rfl
  have hBridge14 : (q11EdgeS002G013082Y * q11EdgeS002G013082Y) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G013082Y ^ 2) = (q11EdgeS002G013082Y * q11EdgeS002G013082Y) := pow_two q11EdgeS002G013082Y
  have hBridge16 : (q11EdgeS002G013082Y ^ 2) = N3.frac (6607008666950320689062500000000) (246666914156427120907623517041601) := hBridge15.trans hBridge14
  have hInt17 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246666914156427120907623517041601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((22104363109022900891551887609236198010601 : Int) * 246666914156427120907623517041601 + (6607008666950320689062500000000 : Int) * 6166672853910678022690587926040025000000) * (6166672853910678022690587926040025000000 : Int) = (22269538325696658908778450109236198010601 : Int) * 6166672853910678022690587926040025000000 * 246666914156427120907623517041601 := rfl
  have hBridge21 : ((q11EdgeS002G013082P02U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = N3.frac (22269538325696658908778450109236198010601) (6166672853910678022690587926040025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G013082P02LogArgument = N3.frac (22269538325696658908778450109236198010601) (6166672853910678022690587926040025000000) := rfl
  have hInt23 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22269538325696658908778450109236198010601 : Int) * 6166672853910678022690587926040025000000 = (22269538325696658908778450109236198010601 : Int) * 6166672853910678022690587926040025000000 := rfl
  have hBridge26 : ((q11EdgeS002G013082P02U ^ 2) + (q11EdgeS002G013082Y ^ 2)) = q11EdgeS002G013082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G013082P02AtanArgument_exact : q11EdgeS002G013082P02U / q11EdgeS002G013082Y = q11EdgeS002G013082P02AtanArgument := by
  have hBridge1 : q11EdgeS002G013082P02U = N3.frac (148675361472649195949) (78528165991004005000) := rfl
  have hBridge2 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
  have hInt3 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2570410213750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (148675361472649195949 : Int) * 15705633198200801 * (12852051068750000000 : Int) = (148675361472649195949 : Int) * 78528165991004005000 * (2570410213750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G013082P02U / q11EdgeS002G013082Y) = N3.frac (148675361472649195949) (12852051068750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G013082P02AtanArgument = N3.frac (148675361472649195949) (12852051068750000000) := rfl
  have hInt10 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (148675361472649195949 : Int) * 12852051068750000000 = (148675361472649195949 : Int) * 12852051068750000000 := rfl
  have hBridge13 : (q11EdgeS002G013082P02U / q11EdgeS002G013082Y) = q11EdgeS002G013082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G013082P02LogK : Int := 2
def q11EdgeS002G013082P02LogDown : Rat := ((992659125689 : Rat) / 1099511627776)
def q11EdgeS002G013082P02LogUp : Rat := ((496329562845 : Rat) / 549755813888)
def q11EdgeS002G013082P02LogY : Rat := ((-106852502087 : Rat) / 2092170753465)
theorem q11EdgeS002G013082P02LogK_exact : logRed q11EdgeS002G013082P02LogArgument = q11EdgeS002G013082P02LogK := by
  have hBridge1 : q11EdgeS002G013082P02LogArgument = N3.frac (22269538325696658908778450109236198010601) (6166672853910678022690587926040025000000) := rfl
  have hInt2 : (6166672853910678022690587926040025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2483033404408137850471595918121551650599 : Int) * 22269538325696658908778450109236198010601 + (8966911148592125295687981362499950844466 : Int) * 6166672853910678022690587926040025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G013082P02LogArgument.num = (22269538325696658908778450109236198010601 : Int) ∧ q11EdgeS002G013082P02LogArgument.den = (6166672853910678022690587926040025000000 : Nat) := N3.canonical hInt2 (-2483033404408137850471595918121551650599) (8966911148592125295687981362499950844466) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 22269538325696658908778450109236198010601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (22269538325696658908778450109236198010601 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 22269538325696658908778450109236198010601 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6166672853910678022690587926040025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6166672853910678022690587926040025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6166672853910678022690587926040025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24666691415642712090762351704160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22269538325696658908778450109236198010601 : Int) * 1 * (24666691415642712090762351704160100000000 : Int) = (22269538325696658908778450109236198010601 : Int) * 6166672853910678022690587926040025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G013082P02LogArgument / pow2z (2 : Int)) = N3.frac (22269538325696658908778450109236198010601) (24666691415642712090762351704160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (24666691415642712090762351704160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24666691415642712090762351704160099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (22269538325696658908778450109236198010601 : Int) * 3 ≤ (4 : Int) * 24666691415642712090762351704160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31858150685480871636714056488931805968197 rfl
  have hBridge42 : (q11EdgeS002G013082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (24666691415642712090762351704160100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24666691415642712090762351704160099999999 rfl
  have hInt45 : (2 : Int) * 24666691415642712090762351704160100000000 ≤ (22269538325696658908778450109236198010601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17475232145804552544810646919388394031803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G013082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G013082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G013082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 22269538325696658908778450109236198010601 : Int) - (Nat.log2 6166672853910678022690587926040025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G013082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G013082P02LogDown_exact : rdn (q11EdgeS002G013082P02LogArgument / pow2z q11EdgeS002G013082P02LogK) = q11EdgeS002G013082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G013082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P02LogArgument = N3.frac (22269538325696658908778450109236198010601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24666691415642712090762351704160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22269538325696658908778450109236198010601 : Int) * 1 * (24666691415642712090762351704160100000000 : Int) = (22269538325696658908778450109236198010601 : Int) * 6166672853910678022690587926040025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P02LogArgument / pow2z q11EdgeS002G013082P02LogK) = N3.frac (22269538325696658908778450109236198010601) (24666691415642712090762351704160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24666691415642712090762351704160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (992659125689 : Int) * 24666691415642712090762351704160100000000 ≤ (22269538325696658908778450109236198010601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14494803974740319227613036618549514053376 rfl
  have hInt18 : (22269538325696658908778450109236198010601 : Int) * 1099511627776 < ((992659125689 : Int)+1) * 24666691415642712090762351704160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10171887440902392863149315085610585946623 rfl
  have hBridge19 : (rdn (q11EdgeS002G013082P02LogArgument / pow2z q11EdgeS002G013082P02LogK)) = N3.frac (992659125689) 1099511627776 := root129_rdn_cert (992659125689 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P02LogDown = N3.frac (992659125689) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992659125689 : Int) * 1099511627776 = (992659125689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G013082P02LogArgument / pow2z q11EdgeS002G013082P02LogK)) = q11EdgeS002G013082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P02LogUp_exact : rup (q11EdgeS002G013082P02LogArgument / pow2z q11EdgeS002G013082P02LogK) = q11EdgeS002G013082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G013082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G013082P02LogK]
  have hBridge8 : pow2z q11EdgeS002G013082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P02LogArgument = N3.frac (22269538325696658908778450109236198010601) (6166672853910678022690587926040025000000) := rfl
  have hInt10 : (6166672853910678022690587926040025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24666691415642712090762351704160100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22269538325696658908778450109236198010601 : Int) * 1 * (24666691415642712090762351704160100000000 : Int) = (22269538325696658908778450109236198010601 : Int) * 6166672853910678022690587926040025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P02LogArgument / pow2z q11EdgeS002G013082P02LogK) = N3.frac (22269538325696658908778450109236198010601) (24666691415642712090762351704160100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24666691415642712090762351704160100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((992659125690 : Int)-1) * 24666691415642712090762351704160100000000 < (22269538325696658908778450109236198010601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14494803974740319227613036618549514053375 rfl
  have hInt18 : (22269538325696658908778450109236198010601 : Int) * 1099511627776 ≤ (992659125690 : Int) * 24666691415642712090762351704160100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10171887440902392863149315085610585946624 rfl
  have hBridge19 : (rup (q11EdgeS002G013082P02LogArgument / pow2z q11EdgeS002G013082P02LogK)) = N3.frac (992659125690) 1099511627776 := root129_rup_cert (992659125690 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G013082P02LogUp = N3.frac (496329562845) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (992659125690 : Int) * 549755813888 = (496329562845 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G013082P02LogArgument / pow2z q11EdgeS002G013082P02LogK)) = q11EdgeS002G013082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G013082P02LogY_exact : logCoordinate q11EdgeS002G013082P02LogDown = q11EdgeS002G013082P02LogY := by
  have hBridge1 : q11EdgeS002G013082P02LogDown = N3.frac (992659125689) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((992659125689 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-106852502087 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G013082P02LogDown - (1 : Rat)) = N3.frac (-106852502087) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((992659125689 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2092170753465 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G013082P02LogDown + (1 : Rat)) = N3.frac (2092170753465) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-106852502087 : Int) * 1099511627776 * (2092170753465 : Int) = (-106852502087 : Int) * 1099511627776 * (2092170753465 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G013082P02LogDown - (1 : Rat)) / (q11EdgeS002G013082P02LogDown + (1 : Rat))) = N3.frac (-106852502087) (2092170753465) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G013082P02LogDown = ((q11EdgeS002G013082P02LogDown - (1 : Rat)) / (q11EdgeS002G013082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G013082P02LogDown = N3.frac (-106852502087) (2092170753465) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hInt23 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-106852502087 : Int) * 2092170753465 = (-106852502087 : Int) * 2092170753465 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G013082P02LogDown = q11EdgeS002G013082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G013082P02LogH0 : Rat := ((41278011829925153339036055179436196865354870775804434601424381364171002347810002121539288035624402335770515426386112036595956 : Rat) / 41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375)
def q11EdgeS002G013082P02LogH1 : Rat := ((3145615639125378104303269529270192903329321109121844964250553200353107588641230375218926697701897349 : Rat) / 9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375)
def q11EdgeS002G013082P02LogH2 : Rat := ((431312724110564617673550038309865257394802698181859169590115995270560878496 : Rat) / 2152544959318430200546679719759881271833917946226664761785071650148568609375)
def q11EdgeS002G013082P02LogH3 : Rat := ((70395030403093962708327870028606134414002077988509 : Rat) / 491765409652705781258916258295288190871176719599375)
def q11EdgeS002G013082P02LogH4 : Rat := ((1787100747889542035509948 : Rat) / 16049654359399121301522825)
def q11EdgeS002G013082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P02LogP1 : Rat := ((11417457202252339355569 : Rat) / 4377178461654305809506225)
def q11EdgeS002G013082P02LogP2 : Rat := ((130358328965263816389242310866244978211313761 : Rat) / 19159691285170355113983750323193046397578313750625)
def q11EdgeS002G013082P02LogP3 : Rat := ((1488360641918031104987506635536666530363274002367882082755601685009 : Rat) / 83865388025393384436883625445190179422100699203636289420197596759035140625)
def q11EdgeS002G013082P02LogP4 : Rat := ((16993293930615939298535484893084746818375948221376860072467187209175272541738021587965121 : Rat) / 367093770143032854010528306262655905437474166723820767977904923442813334784871872290411954687890625)
def q11EdgeS002G013082P02LogP5 : Rat := ((194020206178101921279505025166944708721212995840390831251888277130655552622240988053895960308983570679189108849 : Rat) / 1606834944077559884228371170451303262403431235361138220522279742012287037591871192156575556638537261779373534656018056640625)
def q11EdgeS002G013082P02LogP6 : Rat := ((2215217400410653609597068455842795182902729483973231640221990585763972847633630656998758255210648548414925038694572123864440055330081 : Rat) / 7033403308649796077509637490774457781399254367890323128153006985013162463102187711466087363850038483312058274774300587004980566428219703613525390625)
theorem q11EdgeS002G013082P02LogH6_exact : hsum (q11EdgeS002G013082P02LogY ^ 2) 6 0 = q11EdgeS002G013082P02LogH6 := by
  have hBridge1 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hInt2 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106852502087 : Int) * (-106852502087 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 2092170753465 * 2092170753465 := rfl
  have hBridge6 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02LogY ^ 2) = (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) := pow_two q11EdgeS002G013082P02LogY
  have hBridge8 : (q11EdgeS002G013082P02LogY ^ 2) = N3.frac (11417457202252339355569) (4377178461654305809506225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G013082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G013082P02LogH5_exact : hsum (q11EdgeS002G013082P02LogY ^ 2) 5 1 = q11EdgeS002G013082P02LogH5 := by
  have hBridge1 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hInt2 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106852502087 : Int) * (-106852502087 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 2092170753465 * 2092170753465 := rfl
  have hBridge6 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02LogY ^ 2) = (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) := pow_two q11EdgeS002G013082P02LogY
  have hBridge8 : (q11EdgeS002G013082P02LogY ^ 2) = N3.frac (11417457202252339355569) (4377178461654305809506225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11417457202252339355569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4377178461654305809506225 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH6)) = q11EdgeS002G013082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P02LogY ^ 2) 5 0 q11EdgeS002G013082P02LogH6 q11EdgeS002G013082P02LogH5 q11EdgeS002G013082P02LogH6_exact hBridge32
theorem q11EdgeS002G013082P02LogH4_exact : hsum (q11EdgeS002G013082P02LogY ^ 2) 4 2 = q11EdgeS002G013082P02LogH4 := by
  have hBridge1 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hInt2 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106852502087 : Int) * (-106852502087 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 2092170753465 * 2092170753465 := rfl
  have hBridge6 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02LogY ^ 2) = (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) := pow_two q11EdgeS002G013082P02LogY
  have hBridge8 : (q11EdgeS002G013082P02LogY ^ 2) = N3.frac (11417457202252339355569) (4377178461654305809506225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P02LogH4 = N3.frac (1787100747889542035509948) (16049654359399121301522825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48148963078197363904568475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11417457202252339355569 : Int) * (1 : Int) * (48148963078197363904568475 : Int) = (11417457202252339355569 : Int) * 4377178461654305809506225 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH5) = N3.frac (11417457202252339355569) (48148963078197363904568475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48148963078197363904568475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16049654359399121301522825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48148963078197363904568475 + (11417457202252339355569 : Int) * 9) * (16049654359399121301522825 : Int) = (1787100747889542035509948 : Int) * 9 * 48148963078197363904568475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH5)) = N3.frac (1787100747889542035509948) (16049654359399121301522825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16049654359399121301522825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16049654359399121301522825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1787100747889542035509948 : Int) * 16049654359399121301522825 = (1787100747889542035509948 : Int) * 16049654359399121301522825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH5)) = q11EdgeS002G013082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P02LogY ^ 2) 4 1 q11EdgeS002G013082P02LogH5 q11EdgeS002G013082P02LogH4 q11EdgeS002G013082P02LogH5_exact hBridge32
theorem q11EdgeS002G013082P02LogH3_exact : hsum (q11EdgeS002G013082P02LogY ^ 2) 3 3 = q11EdgeS002G013082P02LogH3 := by
  have hBridge1 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hInt2 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106852502087 : Int) * (-106852502087 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 2092170753465 * 2092170753465 := rfl
  have hBridge6 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02LogY ^ 2) = (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) := pow_two q11EdgeS002G013082P02LogY
  have hBridge8 : (q11EdgeS002G013082P02LogY ^ 2) = N3.frac (11417457202252339355569) (4377178461654305809506225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P02LogH3 = N3.frac (70395030403093962708327870028606134414002077988509) (491765409652705781258916258295288190871176719599375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P02LogH4 = N3.frac (1787100747889542035509948) (16049654359399121301522825) := rfl
  have hInt19 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16049654359399121301522825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (70252201378957968751273751185041170124453817085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11417457202252339355569 : Int) * (1787100747889542035509948 : Int) * (70252201378957968751273751185041170124453817085625 : Int) = (20404146305141993864874120509280612792608700412 : Int) * 4377178461654305809506225 * 16049654359399121301522825 := rfl
  have hBridge23 : ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH4) = N3.frac (20404146305141993864874120509280612792608700412) (70252201378957968751273751185041170124453817085625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (70252201378957968751273751185041170124453817085625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (491765409652705781258916258295288190871176719599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 70252201378957968751273751185041170124453817085625 + (20404146305141993864874120509280612792608700412 : Int) * 7) * (491765409652705781258916258295288190871176719599375 : Int) = (70395030403093962708327870028606134414002077988509 : Int) * 7 * 70252201378957968751273751185041170124453817085625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH4)) = N3.frac (70395030403093962708327870028606134414002077988509) (491765409652705781258916258295288190871176719599375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (491765409652705781258916258295288190871176719599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (491765409652705781258916258295288190871176719599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (70395030403093962708327870028606134414002077988509 : Int) * 491765409652705781258916258295288190871176719599375 = (70395030403093962708327870028606134414002077988509 : Int) * 491765409652705781258916258295288190871176719599375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH4)) = q11EdgeS002G013082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P02LogY ^ 2) 3 2 q11EdgeS002G013082P02LogH4 q11EdgeS002G013082P02LogH3 q11EdgeS002G013082P02LogH4_exact hBridge32
theorem q11EdgeS002G013082P02LogH2_exact : hsum (q11EdgeS002G013082P02LogY ^ 2) 2 4 = q11EdgeS002G013082P02LogH2 := by
  have hBridge1 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hInt2 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106852502087 : Int) * (-106852502087 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 2092170753465 * 2092170753465 := rfl
  have hBridge6 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02LogY ^ 2) = (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) := pow_two q11EdgeS002G013082P02LogY
  have hBridge8 : (q11EdgeS002G013082P02LogY ^ 2) = N3.frac (11417457202252339355569) (4377178461654305809506225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P02LogH2 = N3.frac (431312724110564617673550038309865257394802698181859169590115995270560878496) (2152544959318430200546679719759881271833917946226664761785071650148568609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P02LogH3 = N3.frac (70395030403093962708327870028606134414002077988509) (491765409652705781258916258295288190871176719599375) := rfl
  have hInt19 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (491765409652705781258916258295288190871176719599375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2152544959318430200546679719759881271833917946226664761785071650148568609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11417457202252339355569 : Int) * (70395030403093962708327870028606134414002077988509 : Int) * (2152544959318430200546679719759881271833917946226664761785071650148568609375 : Int) = (803732246878577564214094357889003028019108936526217233101665240847156621 : Int) * 4377178461654305809506225 * 491765409652705781258916258295288190871176719599375 := rfl
  have hBridge23 : ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH3) = N3.frac (803732246878577564214094357889003028019108936526217233101665240847156621) (2152544959318430200546679719759881271833917946226664761785071650148568609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2152544959318430200546679719759881271833917946226664761785071650148568609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2152544959318430200546679719759881271833917946226664761785071650148568609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2152544959318430200546679719759881271833917946226664761785071650148568609375 + (803732246878577564214094357889003028019108936526217233101665240847156621 : Int) * 5) * (2152544959318430200546679719759881271833917946226664761785071650148568609375 : Int) = (431312724110564617673550038309865257394802698181859169590115995270560878496 : Int) * 5 * 2152544959318430200546679719759881271833917946226664761785071650148568609375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH3)) = N3.frac (431312724110564617673550038309865257394802698181859169590115995270560878496) (2152544959318430200546679719759881271833917946226664761785071650148568609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2152544959318430200546679719759881271833917946226664761785071650148568609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2152544959318430200546679719759881271833917946226664761785071650148568609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (431312724110564617673550038309865257394802698181859169590115995270560878496 : Int) * 2152544959318430200546679719759881271833917946226664761785071650148568609375 = (431312724110564617673550038309865257394802698181859169590115995270560878496 : Int) * 2152544959318430200546679719759881271833917946226664761785071650148568609375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH3)) = q11EdgeS002G013082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P02LogY ^ 2) 2 3 q11EdgeS002G013082P02LogH3 q11EdgeS002G013082P02LogH2 q11EdgeS002G013082P02LogH3_exact hBridge32
theorem q11EdgeS002G013082P02LogH1_exact : hsum (q11EdgeS002G013082P02LogY ^ 2) 1 5 = q11EdgeS002G013082P02LogH1 := by
  have hBridge1 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hInt2 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106852502087 : Int) * (-106852502087 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 2092170753465 * 2092170753465 := rfl
  have hBridge6 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02LogY ^ 2) = (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) := pow_two q11EdgeS002G013082P02LogY
  have hBridge8 : (q11EdgeS002G013082P02LogY ^ 2) = N3.frac (11417457202252339355569) (4377178461654305809506225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P02LogH1 = N3.frac (3145615639125378104303269529270192903329321109121844964250553200353107588641230375218926697701897349) (9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P02LogH2 = N3.frac (431312724110564617673550038309865257394802698181859169590115995270560878496) (2152544959318430200546679719759881271833917946226664761785071650148568609375) := rfl
  have hInt19 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2152544959318430200546679719759881271833917946226664761785071650148568609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11417457202252339355569 : Int) * (431312724110564617673550038309865257394802698181859169590115995270560878496 : Int) * (9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375 : Int) = (4924494568319242213194020134136823475375460484711727106255522009037946592882134512068863149944224 : Int) * 4377178461654305809506225 * 2152544959318430200546679719759881271833917946226664761785071650148568609375 := rfl
  have hBridge23 : ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH2) = N3.frac (4924494568319242213194020134136823475375460484711727106255522009037946592882134512068863149944224) (9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375 + (4924494568319242213194020134136823475375460484711727106255522009037946592882134512068863149944224 : Int) * 3) * (9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375 : Int) = (3145615639125378104303269529270192903329321109121844964250553200353107588641230375218926697701897349 : Int) * 3 * 9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH2)) = N3.frac (3145615639125378104303269529270192903329321109121844964250553200353107588641230375218926697701897349) (9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3145615639125378104303269529270192903329321109121844964250553200353107588641230375218926697701897349 : Int) * 9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375 = (3145615639125378104303269529270192903329321109121844964250553200353107588641230375218926697701897349 : Int) * 9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH2)) = q11EdgeS002G013082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P02LogY ^ 2) 1 4 q11EdgeS002G013082P02LogH2 q11EdgeS002G013082P02LogH1 q11EdgeS002G013082P02LogH2_exact hBridge32
theorem q11EdgeS002G013082P02LogH0_exact : hsum (q11EdgeS002G013082P02LogY ^ 2) 0 6 = q11EdgeS002G013082P02LogH0 := by
  have hBridge1 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hInt2 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-106852502087 : Int) * (-106852502087 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 2092170753465 * 2092170753465 := rfl
  have hBridge6 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02LogY ^ 2) = (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) := pow_two q11EdgeS002G013082P02LogY
  have hBridge8 : (q11EdgeS002G013082P02LogY ^ 2) = N3.frac (11417457202252339355569) (4377178461654305809506225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G013082P02LogH0 = N3.frac (41278011829925153339036055179436196865354870775804434601424381364171002347810002121539288035624402335770515426386112036595956) (41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G013082P02LogH1 = N3.frac (3145615639125378104303269529270192903329321109121844964250553200353107588641230375218926697701897349) (9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375) := rfl
  have hInt19 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (11417457202252339355569 : Int) * (3145615639125378104303269529270192903329321109121844964250553200353107588641230375218926697701897349 : Int) * (41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375 : Int) = (35914931934449643841195137852746463666802401535220274685867985855635049618641522853848748568612616766594703548315249486581 : Int) * 4377178461654305809506225 * 9422073433671176586270226527408168239561836945911399711432893035032208926145044722120573503655859375 := rfl
  have hBridge23 : ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH1) = N3.frac (35914931934449643841195137852746463666802401535220274685867985855635049618641522853848748568612616766594703548315249486581) (41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375 + (35914931934449643841195137852746463666802401535220274685867985855635049618641522853848748568612616766594703548315249486581 : Int) * 1) * (41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375 : Int) = (41278011829925153339036055179436196865354870775804434601424381364171002347810002121539288035624402335770515426386112036595956 : Int) * 1 * 41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH1)) = N3.frac (41278011829925153339036055179436196865354870775804434601424381364171002347810002121539288035624402335770515426386112036595956) (41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (41278011829925153339036055179436196865354870775804434601424381364171002347810002121539288035624402335770515426386112036595956 : Int) * 41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375 = (41278011829925153339036055179436196865354870775804434601424381364171002347810002121539288035624402335770515426386112036595956 : Int) * 41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G013082P02LogY ^ 2) * q11EdgeS002G013082P02LogH1)) = q11EdgeS002G013082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G013082P02LogY ^ 2) 0 5 q11EdgeS002G013082P02LogH1 q11EdgeS002G013082P02LogH0 q11EdgeS002G013082P02LogH1_exact hBridge32
theorem q11EdgeS002G013082P02LogP0_exact : (q11EdgeS002G013082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P02LogP0 := by
  have hBridge1 : q11EdgeS002G013082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G013082P02LogP1_exact : (q11EdgeS002G013082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P02LogP1 := by
  have hBridge1 : q11EdgeS002G013082P02LogP1 = N3.frac (11417457202252339355569) (4377178461654305809506225) := rfl
  have hBridge2 : q11EdgeS002G013082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hInt4 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106852502087 : Int) * (-106852502087 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 2092170753465 * 2092170753465 := rfl
  have hBridge8 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P02LogY ^ 2) = (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) := pow_two q11EdgeS002G013082P02LogY
  have hBridge10 : (q11EdgeS002G013082P02LogY ^ 2) = N3.frac (11417457202252339355569) (4377178461654305809506225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (11417457202252339355569 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 1 * 4377178461654305809506225 := rfl
  have hBridge15 : (q11EdgeS002G013082P02LogP0 * (q11EdgeS002G013082P02LogY ^ 2)) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11417457202252339355569 : Int) * 4377178461654305809506225 = (11417457202252339355569 : Int) * 4377178461654305809506225 := rfl
  have hBridge19 : (q11EdgeS002G013082P02LogP0 * (q11EdgeS002G013082P02LogY ^ 2)) = q11EdgeS002G013082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P02LogY ^ 2) 0 q11EdgeS002G013082P02LogP0 q11EdgeS002G013082P02LogP1 q11EdgeS002G013082P02LogP0_exact hBridge19
theorem q11EdgeS002G013082P02LogP2_exact : (q11EdgeS002G013082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P02LogP2 := by
  have hBridge1 : q11EdgeS002G013082P02LogP2 = N3.frac (130358328965263816389242310866244978211313761) (19159691285170355113983750323193046397578313750625) := rfl
  have hBridge2 : q11EdgeS002G013082P02LogP1 = N3.frac (11417457202252339355569) (4377178461654305809506225) := rfl
  have hBridge3 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hInt4 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106852502087 : Int) * (-106852502087 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 2092170753465 * 2092170753465 := rfl
  have hBridge8 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P02LogY ^ 2) = (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) := pow_two q11EdgeS002G013082P02LogY
  have hBridge10 : (q11EdgeS002G013082P02LogY ^ 2) = N3.frac (11417457202252339355569) (4377178461654305809506225) := hBridge9.trans hBridge8
  have hInt11 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (19159691285170355113983750323193046397578313750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11417457202252339355569 : Int) * (11417457202252339355569 : Int) * (19159691285170355113983750323193046397578313750625 : Int) = (130358328965263816389242310866244978211313761 : Int) * 4377178461654305809506225 * 4377178461654305809506225 := rfl
  have hBridge15 : (q11EdgeS002G013082P02LogP1 * (q11EdgeS002G013082P02LogY ^ 2)) = N3.frac (130358328965263816389242310866244978211313761) (19159691285170355113983750323193046397578313750625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19159691285170355113983750323193046397578313750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (19159691285170355113983750323193046397578313750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (130358328965263816389242310866244978211313761 : Int) * 19159691285170355113983750323193046397578313750625 = (130358328965263816389242310866244978211313761 : Int) * 19159691285170355113983750323193046397578313750625 := rfl
  have hBridge19 : (q11EdgeS002G013082P02LogP1 * (q11EdgeS002G013082P02LogY ^ 2)) = q11EdgeS002G013082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P02LogY ^ 2) 1 q11EdgeS002G013082P02LogP1 q11EdgeS002G013082P02LogP2 q11EdgeS002G013082P02LogP1_exact hBridge19
theorem q11EdgeS002G013082P02LogP3_exact : (q11EdgeS002G013082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P02LogP3 := by
  have hBridge1 : q11EdgeS002G013082P02LogP3 = N3.frac (1488360641918031104987506635536666530363274002367882082755601685009) (83865388025393384436883625445190179422100699203636289420197596759035140625) := rfl
  have hBridge2 : q11EdgeS002G013082P02LogP2 = N3.frac (130358328965263816389242310866244978211313761) (19159691285170355113983750323193046397578313750625) := rfl
  have hBridge3 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hInt4 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106852502087 : Int) * (-106852502087 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 2092170753465 * 2092170753465 := rfl
  have hBridge8 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P02LogY ^ 2) = (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) := pow_two q11EdgeS002G013082P02LogY
  have hBridge10 : (q11EdgeS002G013082P02LogY ^ 2) = N3.frac (11417457202252339355569) (4377178461654305809506225) := hBridge9.trans hBridge8
  have hInt11 : (19159691285170355113983750323193046397578313750625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (83865388025393384436883625445190179422100699203636289420197596759035140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (130358328965263816389242310866244978211313761 : Int) * (11417457202252339355569 : Int) * (83865388025393384436883625445190179422100699203636289420197596759035140625 : Int) = (1488360641918031104987506635536666530363274002367882082755601685009 : Int) * 19159691285170355113983750323193046397578313750625 * 4377178461654305809506225 := rfl
  have hBridge15 : (q11EdgeS002G013082P02LogP2 * (q11EdgeS002G013082P02LogY ^ 2)) = N3.frac (1488360641918031104987506635536666530363274002367882082755601685009) (83865388025393384436883625445190179422100699203636289420197596759035140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83865388025393384436883625445190179422100699203636289420197596759035140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (83865388025393384436883625445190179422100699203636289420197596759035140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1488360641918031104987506635536666530363274002367882082755601685009 : Int) * 83865388025393384436883625445190179422100699203636289420197596759035140625 = (1488360641918031104987506635536666530363274002367882082755601685009 : Int) * 83865388025393384436883625445190179422100699203636289420197596759035140625 := rfl
  have hBridge19 : (q11EdgeS002G013082P02LogP2 * (q11EdgeS002G013082P02LogY ^ 2)) = q11EdgeS002G013082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P02LogY ^ 2) 2 q11EdgeS002G013082P02LogP2 q11EdgeS002G013082P02LogP3 q11EdgeS002G013082P02LogP2_exact hBridge19
theorem q11EdgeS002G013082P02LogP4_exact : (q11EdgeS002G013082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P02LogP4 := by
  have hBridge1 : q11EdgeS002G013082P02LogP4 = N3.frac (16993293930615939298535484893084746818375948221376860072467187209175272541738021587965121) (367093770143032854010528306262655905437474166723820767977904923442813334784871872290411954687890625) := rfl
  have hBridge2 : q11EdgeS002G013082P02LogP3 = N3.frac (1488360641918031104987506635536666530363274002367882082755601685009) (83865388025393384436883625445190179422100699203636289420197596759035140625) := rfl
  have hBridge3 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hInt4 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106852502087 : Int) * (-106852502087 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 2092170753465 * 2092170753465 := rfl
  have hBridge8 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P02LogY ^ 2) = (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) := pow_two q11EdgeS002G013082P02LogY
  have hBridge10 : (q11EdgeS002G013082P02LogY ^ 2) = N3.frac (11417457202252339355569) (4377178461654305809506225) := hBridge9.trans hBridge8
  have hInt11 : (83865388025393384436883625445190179422100699203636289420197596759035140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (367093770143032854010528306262655905437474166723820767977904923442813334784871872290411954687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1488360641918031104987506635536666530363274002367882082755601685009 : Int) * (11417457202252339355569 : Int) * (367093770143032854010528306262655905437474166723820767977904923442813334784871872290411954687890625 : Int) = (16993293930615939298535484893084746818375948221376860072467187209175272541738021587965121 : Int) * 83865388025393384436883625445190179422100699203636289420197596759035140625 * 4377178461654305809506225 := rfl
  have hBridge15 : (q11EdgeS002G013082P02LogP3 * (q11EdgeS002G013082P02LogY ^ 2)) = N3.frac (16993293930615939298535484893084746818375948221376860072467187209175272541738021587965121) (367093770143032854010528306262655905437474166723820767977904923442813334784871872290411954687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (367093770143032854010528306262655905437474166723820767977904923442813334784871872290411954687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (367093770143032854010528306262655905437474166723820767977904923442813334784871872290411954687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16993293930615939298535484893084746818375948221376860072467187209175272541738021587965121 : Int) * 367093770143032854010528306262655905437474166723820767977904923442813334784871872290411954687890625 = (16993293930615939298535484893084746818375948221376860072467187209175272541738021587965121 : Int) * 367093770143032854010528306262655905437474166723820767977904923442813334784871872290411954687890625 := rfl
  have hBridge19 : (q11EdgeS002G013082P02LogP3 * (q11EdgeS002G013082P02LogY ^ 2)) = q11EdgeS002G013082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P02LogY ^ 2) 3 q11EdgeS002G013082P02LogP3 q11EdgeS002G013082P02LogP4 q11EdgeS002G013082P02LogP3_exact hBridge19
theorem q11EdgeS002G013082P02LogP5_exact : (q11EdgeS002G013082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P02LogP5 := by
  have hBridge1 : q11EdgeS002G013082P02LogP5 = N3.frac (194020206178101921279505025166944708721212995840390831251888277130655552622240988053895960308983570679189108849) (1606834944077559884228371170451303262403431235361138220522279742012287037591871192156575556638537261779373534656018056640625) := rfl
  have hBridge2 : q11EdgeS002G013082P02LogP4 = N3.frac (16993293930615939298535484893084746818375948221376860072467187209175272541738021587965121) (367093770143032854010528306262655905437474166723820767977904923442813334784871872290411954687890625) := rfl
  have hBridge3 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hInt4 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106852502087 : Int) * (-106852502087 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 2092170753465 * 2092170753465 := rfl
  have hBridge8 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P02LogY ^ 2) = (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) := pow_two q11EdgeS002G013082P02LogY
  have hBridge10 : (q11EdgeS002G013082P02LogY ^ 2) = N3.frac (11417457202252339355569) (4377178461654305809506225) := hBridge9.trans hBridge8
  have hInt11 : (367093770143032854010528306262655905437474166723820767977904923442813334784871872290411954687890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1606834944077559884228371170451303262403431235361138220522279742012287037591871192156575556638537261779373534656018056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16993293930615939298535484893084746818375948221376860072467187209175272541738021587965121 : Int) * (11417457202252339355569 : Int) * (1606834944077559884228371170451303262403431235361138220522279742012287037591871192156575556638537261779373534656018056640625 : Int) = (194020206178101921279505025166944708721212995840390831251888277130655552622240988053895960308983570679189108849 : Int) * 367093770143032854010528306262655905437474166723820767977904923442813334784871872290411954687890625 * 4377178461654305809506225 := rfl
  have hBridge15 : (q11EdgeS002G013082P02LogP4 * (q11EdgeS002G013082P02LogY ^ 2)) = N3.frac (194020206178101921279505025166944708721212995840390831251888277130655552622240988053895960308983570679189108849) (1606834944077559884228371170451303262403431235361138220522279742012287037591871192156575556638537261779373534656018056640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1606834944077559884228371170451303262403431235361138220522279742012287037591871192156575556638537261779373534656018056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1606834944077559884228371170451303262403431235361138220522279742012287037591871192156575556638537261779373534656018056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (194020206178101921279505025166944708721212995840390831251888277130655552622240988053895960308983570679189108849 : Int) * 1606834944077559884228371170451303262403431235361138220522279742012287037591871192156575556638537261779373534656018056640625 = (194020206178101921279505025166944708721212995840390831251888277130655552622240988053895960308983570679189108849 : Int) * 1606834944077559884228371170451303262403431235361138220522279742012287037591871192156575556638537261779373534656018056640625 := rfl
  have hBridge19 : (q11EdgeS002G013082P02LogP4 * (q11EdgeS002G013082P02LogY ^ 2)) = q11EdgeS002G013082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P02LogY ^ 2) 4 q11EdgeS002G013082P02LogP4 q11EdgeS002G013082P02LogP5 q11EdgeS002G013082P02LogP4_exact hBridge19
theorem q11EdgeS002G013082P02LogP6_exact : (q11EdgeS002G013082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P02LogP6 := by
  have hBridge1 : q11EdgeS002G013082P02LogP6 = N3.frac (2215217400410653609597068455842795182902729483973231640221990585763972847633630656998758255210648548414925038694572123864440055330081) (7033403308649796077509637490774457781399254367890323128153006985013162463102187711466087363850038483312058274774300587004980566428219703613525390625) := rfl
  have hBridge2 : q11EdgeS002G013082P02LogP5 = N3.frac (194020206178101921279505025166944708721212995840390831251888277130655552622240988053895960308983570679189108849) (1606834944077559884228371170451303262403431235361138220522279742012287037591871192156575556638537261779373534656018056640625) := rfl
  have hBridge3 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hInt4 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-106852502087 : Int) * (-106852502087 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 2092170753465 * 2092170753465 := rfl
  have hBridge8 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P02LogY ^ 2) = (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) := pow_two q11EdgeS002G013082P02LogY
  have hBridge10 : (q11EdgeS002G013082P02LogY ^ 2) = N3.frac (11417457202252339355569) (4377178461654305809506225) := hBridge9.trans hBridge8
  have hInt11 : (1606834944077559884228371170451303262403431235361138220522279742012287037591871192156575556638537261779373534656018056640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7033403308649796077509637490774457781399254367890323128153006985013162463102187711466087363850038483312058274774300587004980566428219703613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (194020206178101921279505025166944708721212995840390831251888277130655552622240988053895960308983570679189108849 : Int) * (11417457202252339355569 : Int) * (7033403308649796077509637490774457781399254367890323128153006985013162463102187711466087363850038483312058274774300587004980566428219703613525390625 : Int) = (2215217400410653609597068455842795182902729483973231640221990585763972847633630656998758255210648548414925038694572123864440055330081 : Int) * 1606834944077559884228371170451303262403431235361138220522279742012287037591871192156575556638537261779373534656018056640625 * 4377178461654305809506225 := rfl
  have hBridge15 : (q11EdgeS002G013082P02LogP5 * (q11EdgeS002G013082P02LogY ^ 2)) = N3.frac (2215217400410653609597068455842795182902729483973231640221990585763972847633630656998758255210648548414925038694572123864440055330081) (7033403308649796077509637490774457781399254367890323128153006985013162463102187711466087363850038483312058274774300587004980566428219703613525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7033403308649796077509637490774457781399254367890323128153006985013162463102187711466087363850038483312058274774300587004980566428219703613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7033403308649796077509637490774457781399254367890323128153006985013162463102187711466087363850038483312058274774300587004980566428219703613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2215217400410653609597068455842795182902729483973231640221990585763972847633630656998758255210648548414925038694572123864440055330081 : Int) * 7033403308649796077509637490774457781399254367890323128153006985013162463102187711466087363850038483312058274774300587004980566428219703613525390625 = (2215217400410653609597068455842795182902729483973231640221990585763972847633630656998758255210648548414925038694572123864440055330081 : Int) * 7033403308649796077509637490774457781399254367890323128153006985013162463102187711466087363850038483312058274774300587004980566428219703613525390625 := rfl
  have hBridge19 : (q11EdgeS002G013082P02LogP5 * (q11EdgeS002G013082P02LogY ^ 2)) = q11EdgeS002G013082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P02LogY ^ 2) 5 q11EdgeS002G013082P02LogP5 q11EdgeS002G013082P02LogP6 q11EdgeS002G013082P02LogP5_exact hBridge19
def q11EdgeS002G013082P02LogPositive : QI := ⟨((1411839234495 : Rat) / 1099511627776), ((1411839234497 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082P02LogPositive_exact : logPos q11EdgeS002G013082P02LogArgument q11EdgeS002G013082P02LogK = q11EdgeS002G013082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G013082P02LogArgument q11EdgeS002G013082P02LogK q11EdgeS002G013082P02LogDown q11EdgeS002G013082P02LogUp q11EdgeS002G013082P02LogY q11EdgeS002G013082P02LogH0 q11EdgeS002G013082P02LogP6 q11EdgeS002G013082P02LogPositive
    q11EdgeS002G013082P02LogDown_exact q11EdgeS002G013082P02LogUp_exact q11EdgeS002G013082P02LogY_exact q11EdgeS002G013082P02LogH0_exact q11EdgeS002G013082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P02LogDown = N3.frac (992659125689) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G013082P02LogUp = N3.frac (496329562845) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G013082P02LogY = N3.frac (-106852502087) (2092170753465) := rfl
  have hBridge7 : q11EdgeS002G013082P02LogH0 = N3.frac (41278011829925153339036055179436196865354870775804434601424381364171002347810002121539288035624402335770515426386112036595956) (41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375) := rfl
  have hBridge8 : q11EdgeS002G013082P02LogP6 = N3.frac (2215217400410653609597068455842795182902729483973231640221990585763972847633630656998758255210648548414925038694572123864440055330081) (7033403308649796077509637490774457781399254367890323128153006985013162463102187711466087363850038483312058274774300587004980566428219703613525390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (992659125689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 992659125688 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G013082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2092170753465 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2092170753464 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-106852502087 : Int) * 1 < (0 : Int) * 2092170753465 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106852502086 rfl
  have hBridge16 : q11EdgeS002G013082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G013082P02LogY) = N3.frac (106852502087) (2092170753465) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-106852502087) (2092170753465))
  have hInt18 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86285508941545749794541390033194868658574182918495259756726088230744044592645240235505229001724023997899033447988680737067177293115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-106852502087 : Int) * (41278011829925153339036055179436196865354870775804434601424381364171002347810002121539288035624402335770515426386112036595956 : Int) * (86285508941545749794541390033194868658574182918495259756726088230744044592645240235505229001724023997899033447988680737067177293115234375 : Int) = (-4410658845204288136213145104628953385038674187567258657352553722887765935394250151571251202479050580931046674350987731258185208865760172 : Int) * 2092170753465 * 41242096897990703695194860041583450401688068374269214326738513378315367298191360598685439287055789719003920722837796787109375 := rfl
  have hBridge22 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogH0) = N3.frac (-4410658845204288136213145104628953385038674187567258657352553722887765935394250151571251202479050580931046674350987731258185208865760172) (86285508941545749794541390033194868658574182918495259756726088230744044592645240235505229001724023997899033447988680737067177293115234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (86285508941545749794541390033194868658574182918495259756726088230744044592645240235505229001724023997899033447988680737067177293115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86285508941545749794541390033194868658574182918495259756726088230744044592645240235505229001724023997899033447988680737067177293115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4410658845204288136213145104628953385038674187567258657352553722887765935394250151571251202479050580931046674350987731258185208865760172 : Int) * (86285508941545749794541390033194868658574182918495259756726088230744044592645240235505229001724023997899033447988680737067177293115234375 : Int) = (-8821317690408576272426290209257906770077348375134517314705107445775531870788500303142502404958101161862093348701975462516370417731520344 : Int) * 1 * 86285508941545749794541390033194868658574182918495259756726088230744044592645240235505229001724023997899033447988680737067177293115234375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogH0)) = N3.frac (-8821317690408576272426290209257906770077348375134517314705107445775531870788500303142502404958101161862093348701975462516370417731520344) (86285508941545749794541390033194868658574182918495259756726088230744044592645240235505229001724023997899033447988680737067177293115234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (7033403308649796077509637490774457781399254367890323128153006985013162463102187711466087363850038483312058274774300587004980566428219703613525390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14715080699681067811301939809872609322886910272858289641510192377640396073370959325587868019821650616900234789454536461932601979371810901147668399668814697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106852502087 : Int) * (2215217400410653609597068455842795182902729483973231640221990585763972847633630656998758255210648548414925038694572123864440055330081 : Int) * (14715080699681067811301939809872609322886910272858289641510192377640396073370959325587868019821650616900234789454536461932601979371810901147668399668814697265625 : Int) = (236701521900538079476504840407024139625027448904246166888954682208639261191183852788346997621304302644129298239060323620797103517243875526379047 : Int) * 2092170753465 * 7033403308649796077509637490774457781399254367890323128153006985013162463102187711466087363850038483312058274774300587004980566428219703613525390625 := rfl
  have hBridge32 : ((-q11EdgeS002G013082P02LogY) * q11EdgeS002G013082P02LogP6) = N3.frac (236701521900538079476504840407024139625027448904246166888954682208639261191183852788346997621304302644129298239060323620797103517243875526379047) (14715080699681067811301939809872609322886910272858289641510192377640396073370959325587868019821650616900234789454536461932601979371810901147668399668814697265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2092170753465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-106852502087 : Int) * (-106852502087 : Int) * (4377178461654305809506225 : Int) = (11417457202252339355569 : Int) * 2092170753465 * 2092170753465 := rfl
  have hBridge37 : (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) = N3.frac (11417457202252339355569) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G013082P02LogY ^ 2) = (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogY) := pow_two q11EdgeS002G013082P02LogY
  have hBridge39 : (q11EdgeS002G013082P02LogY ^ 2) = N3.frac (11417457202252339355569) (4377178461654305809506225) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4377178461654305809506225 - (11417457202252339355569 : Int) * 1) * (4377178461654305809506225 : Int) = (4365761004452053470150656 : Int) * 1 * 4377178461654305809506225 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G013082P02LogY ^ 2)) = N3.frac (4365761004452053470150656) (4377178461654305809506225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14715080699681067811301939809872609322886910272858289641510192377640396073370959325587868019821650616900234789454536461932601979371810901147668399668814697265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4377178461654305809506225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (14676697799466210922429520480429149169870670438189865954991374447815347129842246231745902485327658832192806557179918568877818872169752949984812492390400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4365761004452053470150656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (236701521900538079476504840407024139625027448904246166888954682208639261191183852788346997621304302644129298239060323620797103517243875526379047 : Int) * 4377178461654305809506225 * (14676697799466210922429520480429149169870670438189865954991374447815347129842246231745902485327658832192806557179918568877818872169752949984812492390400000000000 : Int) = (236701521900538079476504840407024139625027448904246166888954682208639261191183852788346997621304302644129298239060323620797103517243875526379047 : Int) * 14715080699681067811301939809872609322886910272858289641510192377640396073370959325587868019821650616900234789454536461932601979371810901147668399668814697265625 * (4365761004452053470150656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G013082P02LogY) * q11EdgeS002G013082P02LogP6) / ((1 : Rat) - (q11EdgeS002G013082P02LogY ^ 2))) = N3.frac (236701521900538079476504840407024139625027448904246166888954682208639261191183852788346997621304302644129298239060323620797103517243875526379047) (14676697799466210922429520480429149169870670438189865954991374447815347129842246231745902485327658832192806557179918568877818872169752949984812492390400000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (14676697799466210922429520480429149169870670438189865954991374447815347129842246231745902485327658832192806557179918568877818872169752949984812492390400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (236701521900538079476504840407024139625027448904246166888954682208639261191183852788346997621304302644129298239060323620797103517243875526379047 : Int) * (7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 : Int) = (236701521900538079476504840407024139625027448904246166888954682208639261191183852788346997621304302644129298239060323620797103517243875526379047 : Int) * 1 * 14676697799466210922429520480429149169870670438189865954991374447815347129842246231745902485327658832192806557179918568877818872169752949984812492390400000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G013082P02LogY) * q11EdgeS002G013082P02LogP6) / ((1 : Rat) - (q11EdgeS002G013082P02LogY ^ 2)))) = N3.frac (236701521900538079476504840407024139625027448904246166888954682208639261191183852788346997621304302644129298239060323620797103517243875526379047) (7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G013082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G013082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G013082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G013082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((496329562845 : Int) * 1099511627776 - (992659125689 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS002G013082P02LogUp - q11EdgeS002G013082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (992659125689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (992659125689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (992659125689 : Int) = (1 : Int) * 1099511627776 * (992659125689 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G013082P02LogUp - q11EdgeS002G013082P02LogDown) / q11EdgeS002G013082P02LogDown) = N3.frac (1) (992659125689) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (86285508941545749794541390033194868658574182918495259756726088230744044592645240235505229001724023997899033447988680737067177293115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1467669779946621092242952048042914916987067043818986595499137444781534712984224623174590248532765883219280655717991856887781887216975294998481249239040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8821317690408576272426290209257906770077348375134517314705107445775531870788500303142502404958101161862093348701975462516370417731520344 : Int) * 7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 - (236701521900538079476504840407024139625027448904246166888954682208639261191183852788346997621304302644129298239060323620797103517243875526379047 : Int) * 86285508941545749794541390033194868658574182918495259756726088230744044592645240235505229001724023997899033447988680737067177293115234375) * (1467669779946621092242952048042914916987067043818986595499137444781534712984224623174590248532765883219280655717991856887781887216975294998481249239040000000000 : Int) = (-150045836807800622887975595638686025550417430721714765202763341026202156753264286061896422842742350103137878201339816385879039580553892940808813750857781674299 : Int) * 86285508941545749794541390033194868658574182918495259756726088230744044592645240235505229001724023997899033447988680737067177293115234375 * 7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P02LogY) * q11EdgeS002G013082P02LogP6) / ((1 : Rat) - (q11EdgeS002G013082P02LogY ^ 2))))) = N3.frac (-150045836807800622887975595638686025550417430721714765202763341026202156753264286061896422842742350103137878201339816385879039580553892940808813750857781674299) (1467669779946621092242952048042914916987067043818986595499137444781534712984224623174590248532765883219280655717991856887781887216975294998481249239040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G013082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1467669779946621092242952048042914916987067043818986595499137444781534712984224623174590248532765883219280655717991856887781887216975294998481249239040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (71663563473956108019675392970845454931009132998973954858356320545973374657432842928446789479138959141566438267480071137098724961766371826097717248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-150045836807800622887975595638686025550417430721714765202763341026202156753264286061896422842742350103137878201339816385879039580553892940808813750857781674299 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1467669779946621092242952048042914916987067043818986595499137444781534712984224623174590248532765883219280655717991856887781887216975294998481249239040000000000) * (71663563473956108019675392970845454931009132998973954858356320545973374657432842928446789479138959141566438267480071137098724961766371826097717248000000000000000000000 : Int) = (92020337066321822092473177577779908593085424318372825367694539875563023444853490804605430768353593752827665212973478271285514881656536999216641004908033859402094589457 : Int) * 1467669779946621092242952048042914916987067043818986595499137444781534712984224623174590248532765883219280655717991856887781887216975294998481249239040000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P02LogY) * q11EdgeS002G013082P02LogP6) / ((1 : Rat) - (q11EdgeS002G013082P02LogY ^ 2))))) + ((q11EdgeS002G013082P02LogK : Rat) * L2.lo)) = N3.frac (92020337066321822092473177577779908593085424318372825367694539875563023444853490804605430768353593752827665212973478271285514881656536999216641004908033859402094589457) (71663563473956108019675392970845454931009132998973954858356320545973374657432842928446789479138959141566438267480071137098724961766371826097717248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (86285508941545749794541390033194868658574182918495259756726088230744044592645240235505229001724023997899033447988680737067177293115234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8821317690408576272426290209257906770077348375134517314705107445775531870788500303142502404958101161862093348701975462516370417731520344 : Int) * 7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 + (236701521900538079476504840407024139625027448904246166888954682208639261191183852788346997621304302644129298239060323620797103517243875526379047 : Int) * 86285508941545749794541390033194868658574182918495259756726088230744044592645240235505229001724023997899033447988680737067177293115234375) * (7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 : Int) = (-750229184039002641036834177117271174742406339560294575958918896638677005856957013030959731846006173821694148398093793670798719782122223109837034266537855613401 : Int) * 86285508941545749794541390033194868658574182918495259756726088230744044592645240235505229001724023997899033447988680737067177293115234375 * 7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P02LogY) * q11EdgeS002G013082P02LogP6) / ((1 : Rat) - (q11EdgeS002G013082P02LogY ^ 2))))) = N3.frac (-750229184039002641036834177117271174742406339560294575958918896638677005856957013030959731846006173821694148398093793670798719782122223109837034266537855613401) (7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (992659125689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-750229184039002641036834177117271174742406339560294575958918896638677005856957013030959731846006173821694148398093793670798719782122223109837034266537855613401 : Int) * 992659125689 + (1 : Int) * 7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000) * (7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 : Int) = (-750229184031610023863603041777777360094499550517754360989571060478288082711360879496595266994392751177841273712151857036734166208841534208604718669737855613401 : Int) * 7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 * 992659125689 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P02LogY) * q11EdgeS002G013082P02LogP6) / ((1 : Rat) - (q11EdgeS002G013082P02LogY ^ 2))))) + ((q11EdgeS002G013082P02LogUp - q11EdgeS002G013082P02LogDown) / q11EdgeS002G013082P02LogDown)) = N3.frac (-750229184031610023863603041777777360094499550517754360989571060478288082711360879496595266994392751177841273712151857036734166208841534208604718669737855613401) (7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G013082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (71663563473956108019675392970845454931009132998973954858356320545973374657432842928446789479138959141566438267480071137098724961766371826097717248000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-750229184031610023863603041777777360094499550517754360989571060478288082711360879496595266994392751177841273712151857036734166208841534208604718669737855613401 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000) * (71663563473956108019675392970845454931009132998973954858356320545973374657432842928446789479138959141566438267480071137098724961766371826097717248000000000000000000000 : Int) = (92020337066394020242775439630661929868280904040748300115683957015122716482060052574729475635044621541593231812386318932661040645827512087735363358001010477645051742703 : Int) * 7338348899733105461214760240214574584935335219094932977495687223907673564921123115872951242663829416096403278589959284438909436084876474992406246195200000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P02LogY) * q11EdgeS002G013082P02LogP6) / ((1 : Rat) - (q11EdgeS002G013082P02LogY ^ 2))))) + ((q11EdgeS002G013082P02LogUp - q11EdgeS002G013082P02LogDown) / q11EdgeS002G013082P02LogDown)) + ((q11EdgeS002G013082P02LogK : Rat) * L2.hi)) = N3.frac (92020337066394020242775439630661929868280904040748300115683957015122716482060052574729475635044621541593231812386318932661040645827512087735363358001010477645051742703) (71663563473956108019675392970845454931009132998973954858356320545973374657432842928446789479138959141566438267480071137098724961766371826097717248000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (71663563473956108019675392970845454931009132998973954858356320545973374657432842928446789479138959141566438267480071137098724961766371826097717248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1411839234495 : Int) * 71663563473956108019675392970845454931009132998973954858356320545973374657432842928446789479138959141566438267480071137098724961766371826097717248000000000000000000000 ≤ (92020337066321822092473177577779908593085424318372825367694539875563023444853490804605430768353593752827665212973478271285514881656536999216641004908033859402094589457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33660662237424665817141202705887539388728436013535509355750661325094822437675823954166408550728242379301120308094942319668457368523005690182644170920544157788517957632 rfl
  have hInt115 : (92020337066321822092473177577779908593085424318372825367694539875563023444853490804605430768353593752827665212973478271285514881656536999216641004908033859402094589457 : Int) * 1099511627776 < ((1411839234495 : Int)+1) * 71663563473956108019675392970845454931009132998973954858356320545973374657432842928446789479138959141566438267480071137098724961766371826097717248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38002901236531442202534190264957915542280696985438445502605659220878552219757018974280380928410716762265317959385128817430267593243366135915073077079455842211482042367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P02LogY) * q11EdgeS002G013082P02LogP6) / ((1 : Rat) - (q11EdgeS002G013082P02LogY ^ 2))))) + ((q11EdgeS002G013082P02LogK : Rat) * L2.lo))) = N3.frac (1411839234495) 1099511627776 := root129_rdn_cert (1411839234495 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (71663563473956108019675392970845454931009132998973954858356320545973374657432842928446789479138959141566438267480071137098724961766371826097717248000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1411839234497 : Int)-1) * 71663563473956108019675392970845454931009132998973954858356320545973374657432842928446789479138959141566438267480071137098724961766371826097717248000000000000000000000 < (92020337066394020242775439630661929868280904040748300115683957015122716482060052574729475635044621541593231812386318932661040645827512087735363358001010477645051742703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41379804524725013976692414110287246603978112637188976836146196037001511597623477838428505951667300617084043465739615354024851157122736965140676720342100771121060118527 rfl
  have hInt119 : (92020337066394020242775439630661929868280904040748300115683957015122716482060052574729475635044621541593231812386318932661040645827512087735363358001010477645051742703 : Int) * 1099511627776 ≤ (1411839234497 : Int) * 71663563473956108019675392970845454931009132998973954858356320545973374657432842928446789479138959141566438267480071137098724961766371826097717248000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30283758949231094042982978860558208327031020361784978022210124508971863059809365090018283527471658524482394801740455783073873804643634860957040527657899228878939881472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P02LogY) * q11EdgeS002G013082P02LogP6) / ((1 : Rat) - (q11EdgeS002G013082P02LogY ^ 2))))) + ((q11EdgeS002G013082P02LogUp - q11EdgeS002G013082P02LogDown) / q11EdgeS002G013082P02LogDown)) + ((q11EdgeS002G013082P02LogK : Rat) * L2.hi))) = N3.frac (1411839234497) 1099511627776 := root129_rup_cert (1411839234497 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G013082P02LogPositive.lo = N3.frac (1411839234495) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G013082P02LogPositive.hi = N3.frac (1411839234497) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1411839234495 : Int) * 1099511627776 = (1411839234495 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS002G013082P02LogY) * q11EdgeS002G013082P02LogP6) / ((1 : Rat) - (q11EdgeS002G013082P02LogY ^ 2))))) + ((q11EdgeS002G013082P02LogK : Rat) * L2.lo))) = q11EdgeS002G013082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1411839234497 : Int) * 1099511627776 = (1411839234497 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G013082P02LogY * q11EdgeS002G013082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS002G013082P02LogY) * q11EdgeS002G013082P02LogP6) / ((1 : Rat) - (q11EdgeS002G013082P02LogY ^ 2))))) + ((q11EdgeS002G013082P02LogUp - q11EdgeS002G013082P02LogDown) / q11EdgeS002G013082P02LogDown)) + ((q11EdgeS002G013082P02LogK : Rat) * L2.hi))) = q11EdgeS002G013082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G013082P02LogValue : QI := ⟨((1411839234495 : Rat) / 1099511627776), ((1411839234497 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G013082P02LogValue_exact : logI q11EdgeS002G013082P02LogArgument = q11EdgeS002G013082P02LogValue := by
  refine q11LogI082_exact q11EdgeS002G013082P02LogArgument q11EdgeS002G013082P02LogK q11EdgeS002G013082P02LogPositive q11EdgeS002G013082P02LogValue q11EdgeS002G013082P02LogK_exact q11EdgeS002G013082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P02LogArgument = N3.frac (22269538325696658908778450109236198010601) (6166672853910678022690587926040025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6166672853910678022690587926040025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6166672853910678022690587926040024999999 rfl
  have hInt7 : (0 : Int) * 6166672853910678022690587926040025000000 < (22269538325696658908778450109236198010601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22269538325696658908778450109236198010600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G013082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P02LogPositive.lo = N3.frac (1411839234495) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G013082P02LogPositive.hi = N3.frac (1411839234497) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G013082P02LogValue.lo = N3.frac (1411839234495) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G013082P02LogValue.hi = N3.frac (1411839234497) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1411839234495 : Int) * 1099511627776 = (1411839234495 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G013082P02LogPositive.lo = q11EdgeS002G013082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1411839234497 : Int) * 1099511627776 = (1411839234497 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G013082P02LogPositive.hi = q11EdgeS002G013082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G013082P02AtanMagnitude : Rat := ((148675361472649195949 : Rat) / 12852051068750000000)
def q11EdgeS002G013082P02AtanReduced : Rat := ((12852051068750000000 : Rat) / 148675361472649195949)
def q11EdgeS002G013082P02AtanRatio : Rat := ((12852051068750000000 : Rat) / 148675361472649195949)
def q11EdgeS002G013082P02AtanDown : Rat := ((23761468361 : Rat) / 274877906944)
def q11EdgeS002G013082P02AtanUp : Rat := ((95045873445 : Rat) / 1099511627776)
def q11EdgeS002G013082P02AtanIndex : Nat := 0
theorem q11EdgeS002G013082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G013082P02AtanArgument = q11EdgeS002G013082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS002G013082P02AtanArgument = N3.frac (148675361472649195949) (12852051068750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (0 : Int) * 12852051068750000000 ≤ (148675361472649195949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148675361472649195949 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G013082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G013082P02AtanMagnitude = N3.frac (148675361472649195949) (12852051068750000000) := rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148675361472649195949 : Int) * 12852051068750000000 = (148675361472649195949 : Int) * 12852051068750000000 := rfl
  have hBridge11 : q11EdgeS002G013082P02AtanArgument = q11EdgeS002G013082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G013082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS002G013082P02AtanMagnitude = q11EdgeS002G013082P02AtanReduced := by
  have hBridge1 : q11EdgeS002G013082P02AtanMagnitude = N3.frac (148675361472649195949) (12852051068750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt5 : (1 : Int) * 12852051068750000000 < (148675361472649195949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135823310403899195948 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G013082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (12852051068750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (148675361472649195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (148675361472649195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 12852051068750000000 * (148675361472649195949 : Int) = (12852051068750000000 : Int) * 1 * (148675361472649195949 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G013082P02AtanMagnitude) = N3.frac (12852051068750000000) (148675361472649195949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G013082P02AtanReduced = N3.frac (12852051068750000000) (148675361472649195949) := rfl
  have hInt14 : (148675361472649195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (148675361472649195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (12852051068750000000 : Int) * 148675361472649195949 = (12852051068750000000 : Int) * 148675361472649195949 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G013082P02AtanMagnitude) = q11EdgeS002G013082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G013082P02AtanIndex_exact : atIdx q11EdgeS002G013082P02AtanReduced = q11EdgeS002G013082P02AtanIndex := by
  have hBridge1 : q11EdgeS002G013082P02AtanReduced = N3.frac (12852051068750000000) (148675361472649195949) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (148675361472649195949 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148675361472649195948 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (12852051068750000000 : Int) * 8 < (1 : Int) * 148675361472649195949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45858952922649195948 rfl
  have hBridge13 : q11EdgeS002G013082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G013082P02AtanIndex]
theorem q11EdgeS002G013082P02AtanRatio_exact : (q11EdgeS002G013082P02AtanReduced - (q11EdgeS002G013082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS002G013082P02AtanReduced * ((q11EdgeS002G013082P02AtanIndex : Rat) / 4)) = q11EdgeS002G013082P02AtanRatio := by
  have hBridge1 : q11EdgeS002G013082P02AtanReduced = N3.frac (12852051068750000000) (148675361472649195949) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G013082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G013082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G013082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G013082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (148675361472649195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (148675361472649195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((12852051068750000000 : Int) * 1 - (0 : Int) * 148675361472649195949) * (148675361472649195949 : Int) = (12852051068750000000 : Int) * 148675361472649195949 * 1 := rfl
  have hBridge16 : (q11EdgeS002G013082P02AtanReduced - ((q11EdgeS002G013082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (12852051068750000000) (148675361472649195949) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (148675361472649195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12852051068750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 148675361472649195949 * 1 := rfl
  have hBridge22 : (q11EdgeS002G013082P02AtanReduced * ((q11EdgeS002G013082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G013082P02AtanReduced * ((q11EdgeS002G013082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (148675361472649195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (148675361472649195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (12852051068750000000 : Int) * 1 * (148675361472649195949 : Int) = (12852051068750000000 : Int) * 148675361472649195949 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P02AtanReduced - ((q11EdgeS002G013082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P02AtanReduced * ((q11EdgeS002G013082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12852051068750000000) (148675361472649195949) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G013082P02AtanRatio = N3.frac (12852051068750000000) (148675361472649195949) := rfl
  have hInt35 : (148675361472649195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (148675361472649195949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (12852051068750000000 : Int) * 148675361472649195949 = (12852051068750000000 : Int) * 148675361472649195949 := rfl
  have hBridge38 : ((q11EdgeS002G013082P02AtanReduced - ((q11EdgeS002G013082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G013082P02AtanReduced * ((q11EdgeS002G013082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G013082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G013082P02AtanDown_exact : rdn q11EdgeS002G013082P02AtanRatio = q11EdgeS002G013082P02AtanDown := by
  have hBridge1 : q11EdgeS002G013082P02AtanRatio = N3.frac (12852051068750000000) (148675361472649195949) := rfl
  have hInt2 : 0 < (148675361472649195949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (95045873444 : Int) * 148675361472649195949 ≤ (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91224040022988521644 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 < ((95045873444 : Int)+1) * 148675361472649195949 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57451321449660674304 rfl
  have hBridge5 : (rdn q11EdgeS002G013082P02AtanRatio) = N3.frac (95045873444) 1099511627776 := root129_rdn_cert (95045873444 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95045873444 : Int) * 274877906944 = (23761468361 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G013082P02AtanRatio) = q11EdgeS002G013082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G013082P02AtanUp_exact : rup q11EdgeS002G013082P02AtanRatio = q11EdgeS002G013082P02AtanUp := by
  have hBridge1 : q11EdgeS002G013082P02AtanRatio = N3.frac (12852051068750000000) (148675361472649195949) := rfl
  have hInt2 : 0 < (148675361472649195949 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((95045873445 : Int)-1) * 148675361472649195949 < (12852051068750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91224040022988521643 rfl
  have hInt4 : (12852051068750000000 : Int) * 1099511627776 ≤ (95045873445 : Int) * 148675361472649195949 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57451321449660674305 rfl
  have hBridge5 : (rup q11EdgeS002G013082P02AtanRatio) = N3.frac (95045873445) 1099511627776 := root129_rup_cert (95045873445 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G013082P02AtanUp = N3.frac (95045873445) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (95045873445 : Int) * 1099511627776 = (95045873445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G013082P02AtanRatio) = q11EdgeS002G013082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G013082P02AtanH0 : Rat := ((8511837435133659640905191973444046513260991274803663710911315635259723286677375155085020011219990783790993300762504213 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G013082P02AtanH1 : Rat := ((37476541349554147473647223646053175622962073563548963665028510854338812129621499952364295681787 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G013082P02AtanH2 : Rat := ((297345552766926128600741144767645242308964621511774010052916442546406133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G013082P02AtanH3 : Rat := ((561925308937587650118057969921969781365248694175 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G013082P02AtanH4 : Rat := ((826055034577020321373607 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G013082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G013082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G013082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G013082P02AtanP1 : Rat := ((564607378670804026321 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G013082P02AtanP2 : Rat := ((318781492049516689355863634404464860795041 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G013082P02AtanP3 : Rat := ((179986382594845372527886321068655026495362462053174283950274161 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G013082P02AtanP4 : Rat := ((101621639673316072225977359172760778520701052100731302417744662495939894150610191681 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G013082P02AtanP5 : Rat := ((57376327592179969158969992604723565684286431809472092537359227495708960800357283736526695376592379235601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G013082P02AtanP6 : Rat := ((32395097919578057255313923290715037988283900169132881711316049700003409525458288088960804889383664409513148232224107064253921 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G013082P02AtanH6_exact : hsum (-q11EdgeS002G013082P02AtanDown ^ 2) 6 0 = q11EdgeS002G013082P02AtanH6 := by
  have hBridge1 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23761468361 : Int) * (23761468361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (564607378670804026321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02AtanDown ^ 2) = (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) := pow_two q11EdgeS002G013082P02AtanDown
  have hBridge8 : (q11EdgeS002G013082P02AtanDown ^ 2) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P02AtanDown ^ 2)) = N3.frac (-564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G013082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G013082P02AtanH5_exact : hsum (-q11EdgeS002G013082P02AtanDown ^ 2) 5 1 = q11EdgeS002G013082P02AtanH5 := by
  have hBridge1 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23761468361 : Int) * (23761468361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (564607378670804026321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02AtanDown ^ 2) = (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) := pow_two q11EdgeS002G013082P02AtanDown
  have hBridge8 : (q11EdgeS002G013082P02AtanDown ^ 2) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P02AtanDown ^ 2)) = N3.frac (-564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-564607378670804026321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH6)) = q11EdgeS002G013082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P02AtanDown ^ 2) 5 0 q11EdgeS002G013082P02AtanH6 q11EdgeS002G013082P02AtanH5 q11EdgeS002G013082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_fc876662ef8ee786 : q11EdgeS002G013082P02AtanH4 = N3.frac (826055034577020321373607) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P02AtanH4_exact : hsum (-q11EdgeS002G013082P02AtanDown ^ 2) 4 2 = q11EdgeS002G013082P02AtanH4 := by
  have hBridge1 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23761468361 : Int) * (23761468361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (564607378670804026321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02AtanDown ^ 2) = (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) := pow_two q11EdgeS002G013082P02AtanDown
  have hBridge8 : (q11EdgeS002G013082P02AtanDown ^ 2) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P02AtanDown ^ 2)) = N3.frac (-564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P02AtanH4 = N3.frac (826055034577020321373607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fc876662ef8ee786
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-564607378670804026321 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-564607378670804026321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH5) = N3.frac (-564607378670804026321) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-564607378670804026321 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826055034577020321373607 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH5)) = N3.frac (826055034577020321373607) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826055034577020321373607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826055034577020321373607 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH5)) = q11EdgeS002G013082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P02AtanDown ^ 2) 4 1 q11EdgeS002G013082P02AtanH5 q11EdgeS002G013082P02AtanH4 q11EdgeS002G013082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b7978f33b505b3e7 : q11EdgeS002G013082P02AtanH3 = N3.frac (561925308937587650118057969921969781365248694175) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P02AtanH3_exact : hsum (-q11EdgeS002G013082P02AtanDown ^ 2) 3 3 = q11EdgeS002G013082P02AtanH3 := by
  have hBridge1 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23761468361 : Int) * (23761468361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (564607378670804026321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02AtanDown ^ 2) = (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) := pow_two q11EdgeS002G013082P02AtanDown
  have hBridge8 : (q11EdgeS002G013082P02AtanDown ^ 2) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P02AtanDown ^ 2)) = N3.frac (-564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P02AtanH3 = N3.frac (561925308937587650118057969921969781365248694175) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b7978f33b505b3e7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P02AtanH4 = N3.frac (826055034577020321373607) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_fc876662ef8ee786
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-564607378670804026321 : Int) * (826055034577020321373607 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-466396767710351825860467711432898948902709847 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH4) = N3.frac (-466396767710351825860467711432898948902709847) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-466396767710351825860467711432898948902709847 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (561925308937587650118057969921969781365248694175 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH4)) = N3.frac (561925308937587650118057969921969781365248694175) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (561925308937587650118057969921969781365248694175 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (561925308937587650118057969921969781365248694175 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH4)) = q11EdgeS002G013082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P02AtanDown ^ 2) 3 2 q11EdgeS002G013082P02AtanH4 q11EdgeS002G013082P02AtanH3 q11EdgeS002G013082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8232174c0dabb849 : q11EdgeS002G013082P02AtanH2 = N3.frac (297345552766926128600741144767645242308964621511774010052916442546406133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P02AtanH2_exact : hsum (-q11EdgeS002G013082P02AtanDown ^ 2) 2 4 = q11EdgeS002G013082P02AtanH2 := by
  have hBridge1 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23761468361 : Int) * (23761468361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (564607378670804026321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02AtanDown ^ 2) = (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) := pow_two q11EdgeS002G013082P02AtanDown
  have hBridge8 : (q11EdgeS002G013082P02AtanDown ^ 2) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P02AtanDown ^ 2)) = N3.frac (-564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P02AtanH2 = N3.frac (297345552766926128600741144767645242308964621511774010052916442546406133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8232174c0dabb849
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P02AtanH3 = N3.frac (561925308937587650118057969921969781365248694175) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b7978f33b505b3e7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-564607378670804026321 : Int) * (561925308937587650118057969921969781365248694175 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-317267175688033088505343703445684520064807169071171523512077579380175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH3) = N3.frac (-317267175688033088505343703445684520064807169071171523512077579380175) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-317267175688033088505343703445684520064807169071171523512077579380175 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297345552766926128600741144767645242308964621511774010052916442546406133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH3)) = N3.frac (297345552766926128600741144767645242308964621511774010052916442546406133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297345552766926128600741144767645242308964621511774010052916442546406133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297345552766926128600741144767645242308964621511774010052916442546406133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH3)) = q11EdgeS002G013082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P02AtanDown ^ 2) 2 3 q11EdgeS002G013082P02AtanH3 q11EdgeS002G013082P02AtanH2 q11EdgeS002G013082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a4144987525734cd : q11EdgeS002G013082P02AtanH1 = N3.frac (37476541349554147473647223646053175622962073563548963665028510854338812129621499952364295681787) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P02AtanH1_exact : hsum (-q11EdgeS002G013082P02AtanDown ^ 2) 1 5 = q11EdgeS002G013082P02AtanH1 := by
  have hBridge1 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23761468361 : Int) * (23761468361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (564607378670804026321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02AtanDown ^ 2) = (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) := pow_two q11EdgeS002G013082P02AtanDown
  have hBridge8 : (q11EdgeS002G013082P02AtanDown ^ 2) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P02AtanDown ^ 2)) = N3.frac (-564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P02AtanH1 = N3.frac (37476541349554147473647223646053175622962073563548963665028510854338812129621499952364295681787) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a4144987525734cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P02AtanH2 = N3.frac (297345552766926128600741144767645242308964621511774010052916442546406133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_8232174c0dabb849
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-564607378670804026321 : Int) * (297345552766926128600741144767645242308964621511774010052916442546406133 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-167883493107155400593652675752132793269062351397538246727364649730154290004962377904887826693 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH2) = N3.frac (-167883493107155400593652675752132793269062351397538246727364649730154290004962377904887826693) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-167883493107155400593652675752132793269062351397538246727364649730154290004962377904887826693 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37476541349554147473647223646053175622962073563548963665028510854338812129621499952364295681787 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH2)) = N3.frac (37476541349554147473647223646053175622962073563548963665028510854338812129621499952364295681787) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37476541349554147473647223646053175622962073563548963665028510854338812129621499952364295681787 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37476541349554147473647223646053175622962073563548963665028510854338812129621499952364295681787 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH2)) = q11EdgeS002G013082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P02AtanDown ^ 2) 1 4 q11EdgeS002G013082P02AtanH2 q11EdgeS002G013082P02AtanH1 q11EdgeS002G013082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0d95411d01766fe2 : q11EdgeS002G013082P02AtanH0 = N3.frac (8511837435133659640905191973444046513260991274803663710911315635259723286677375155085020011219990783790993300762504213) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P02AtanH0_exact : hsum (-q11EdgeS002G013082P02AtanDown ^ 2) 0 6 = q11EdgeS002G013082P02AtanH0 := by
  have hBridge1 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23761468361 : Int) * (23761468361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (564607378670804026321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G013082P02AtanDown ^ 2) = (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) := pow_two q11EdgeS002G013082P02AtanDown
  have hBridge8 : (q11EdgeS002G013082P02AtanDown ^ 2) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G013082P02AtanDown ^ 2)) = N3.frac (-564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G013082P02AtanH0 = N3.frac (8511837435133659640905191973444046513260991274803663710911315635259723286677375155085020011219990783790993300762504213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0d95411d01766fe2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G013082P02AtanH1 = N3.frac (37476541349554147473647223646053175622962073563548963665028510854338812129621499952364295681787) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a4144987525734cd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-564607378670804026321 : Int) * (37476541349554147473647223646053175622962073563548963665028510854338812129621499952364295681787 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-21159531773019763503987648243304851401589760956509583116236655097240834462489517949382024603523759671192073388315627 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH1) = N3.frac (-21159531773019763503987648243304851401589760956509583116236655097240834462489517949382024603523759671192073388315627) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-21159531773019763503987648243304851401589760956509583116236655097240834462489517949382024603523759671192073388315627 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8511837435133659640905191973444046513260991274803663710911315635259723286677375155085020011219990783790993300762504213 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH1)) = N3.frac (8511837435133659640905191973444046513260991274803663710911315635259723286677375155085020011219990783790993300762504213) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8511837435133659640905191973444046513260991274803663710911315635259723286677375155085020011219990783790993300762504213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8511837435133659640905191973444046513260991274803663710911315635259723286677375155085020011219990783790993300762504213 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G013082P02AtanDown ^ 2)) * q11EdgeS002G013082P02AtanH1)) = q11EdgeS002G013082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G013082P02AtanDown ^ 2) 0 5 q11EdgeS002G013082P02AtanH1 q11EdgeS002G013082P02AtanH0 q11EdgeS002G013082P02AtanH1_exact hBridge33
theorem q11EdgeS002G013082P02AtanP0_exact : (q11EdgeS002G013082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G013082P02AtanP0 := by
  have hBridge1 : q11EdgeS002G013082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G013082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_031861e0dedbed5e : q11EdgeS002G013082P02AtanP1 = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P02AtanP1_exact : (q11EdgeS002G013082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G013082P02AtanP1 := by
  have hBridge1 : q11EdgeS002G013082P02AtanP1 = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_031861e0dedbed5e
  have hBridge2 : q11EdgeS002G013082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23761468361 : Int) * (23761468361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (564607378670804026321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P02AtanDown ^ 2) = (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) := pow_two q11EdgeS002G013082P02AtanDown
  have hBridge10 : (q11EdgeS002G013082P02AtanDown ^ 2) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (564607378670804026321 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (564607378670804026321 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P02AtanP0 * (q11EdgeS002G013082P02AtanDown ^ 2)) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (564607378670804026321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (564607378670804026321 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P02AtanP0 * (q11EdgeS002G013082P02AtanDown ^ 2)) = q11EdgeS002G013082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P02AtanDown ^ 2) 0 q11EdgeS002G013082P02AtanP0 q11EdgeS002G013082P02AtanP1 q11EdgeS002G013082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4060ddc9783cb6ec : q11EdgeS002G013082P02AtanP2 = N3.frac (318781492049516689355863634404464860795041) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P02AtanP2_exact : (q11EdgeS002G013082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G013082P02AtanP2 := by
  have hBridge1 : q11EdgeS002G013082P02AtanP2 = N3.frac (318781492049516689355863634404464860795041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4060ddc9783cb6ec
  have hBridge2 : q11EdgeS002G013082P02AtanP1 = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_031861e0dedbed5e
  have hBridge3 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23761468361 : Int) * (23761468361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (564607378670804026321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P02AtanDown ^ 2) = (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) := pow_two q11EdgeS002G013082P02AtanDown
  have hBridge10 : (q11EdgeS002G013082P02AtanDown ^ 2) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (564607378670804026321 : Int) * (564607378670804026321 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (318781492049516689355863634404464860795041 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P02AtanP1 * (q11EdgeS002G013082P02AtanDown ^ 2)) = N3.frac (318781492049516689355863634404464860795041) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (318781492049516689355863634404464860795041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (318781492049516689355863634404464860795041 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P02AtanP1 * (q11EdgeS002G013082P02AtanDown ^ 2)) = q11EdgeS002G013082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P02AtanDown ^ 2) 1 q11EdgeS002G013082P02AtanP1 q11EdgeS002G013082P02AtanP2 q11EdgeS002G013082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3eea00ccb8e7bbad : q11EdgeS002G013082P02AtanP3 = N3.frac (179986382594845372527886321068655026495362462053174283950274161) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P02AtanP3_exact : (q11EdgeS002G013082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G013082P02AtanP3 := by
  have hBridge1 : q11EdgeS002G013082P02AtanP3 = N3.frac (179986382594845372527886321068655026495362462053174283950274161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3eea00ccb8e7bbad
  have hBridge2 : q11EdgeS002G013082P02AtanP2 = N3.frac (318781492049516689355863634404464860795041) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4060ddc9783cb6ec
  have hBridge3 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23761468361 : Int) * (23761468361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (564607378670804026321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P02AtanDown ^ 2) = (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) := pow_two q11EdgeS002G013082P02AtanDown
  have hBridge10 : (q11EdgeS002G013082P02AtanDown ^ 2) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (318781492049516689355863634404464860795041 : Int) * (564607378670804026321 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (179986382594845372527886321068655026495362462053174283950274161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P02AtanP2 * (q11EdgeS002G013082P02AtanDown ^ 2)) = N3.frac (179986382594845372527886321068655026495362462053174283950274161) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (179986382594845372527886321068655026495362462053174283950274161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (179986382594845372527886321068655026495362462053174283950274161 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P02AtanP2 * (q11EdgeS002G013082P02AtanDown ^ 2)) = q11EdgeS002G013082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P02AtanDown ^ 2) 2 q11EdgeS002G013082P02AtanP2 q11EdgeS002G013082P02AtanP3 q11EdgeS002G013082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_466b8189fa36ccfa : q11EdgeS002G013082P02AtanP4 = N3.frac (101621639673316072225977359172760778520701052100731302417744662495939894150610191681) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P02AtanP4_exact : (q11EdgeS002G013082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G013082P02AtanP4 := by
  have hBridge1 : q11EdgeS002G013082P02AtanP4 = N3.frac (101621639673316072225977359172760778520701052100731302417744662495939894150610191681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_466b8189fa36ccfa
  have hBridge2 : q11EdgeS002G013082P02AtanP3 = N3.frac (179986382594845372527886321068655026495362462053174283950274161) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3eea00ccb8e7bbad
  have hBridge3 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23761468361 : Int) * (23761468361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (564607378670804026321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P02AtanDown ^ 2) = (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) := pow_two q11EdgeS002G013082P02AtanDown
  have hBridge10 : (q11EdgeS002G013082P02AtanDown ^ 2) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (179986382594845372527886321068655026495362462053174283950274161 : Int) * (564607378670804026321 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (101621639673316072225977359172760778520701052100731302417744662495939894150610191681 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P02AtanP3 * (q11EdgeS002G013082P02AtanDown ^ 2)) = N3.frac (101621639673316072225977359172760778520701052100731302417744662495939894150610191681) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (101621639673316072225977359172760778520701052100731302417744662495939894150610191681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (101621639673316072225977359172760778520701052100731302417744662495939894150610191681 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P02AtanP3 * (q11EdgeS002G013082P02AtanDown ^ 2)) = q11EdgeS002G013082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P02AtanDown ^ 2) 3 q11EdgeS002G013082P02AtanP3 q11EdgeS002G013082P02AtanP4 q11EdgeS002G013082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d80d73847bc116e1 : q11EdgeS002G013082P02AtanP5 = N3.frac (57376327592179969158969992604723565684286431809472092537359227495708960800357283736526695376592379235601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P02AtanP5_exact : (q11EdgeS002G013082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G013082P02AtanP5 := by
  have hBridge1 : q11EdgeS002G013082P02AtanP5 = N3.frac (57376327592179969158969992604723565684286431809472092537359227495708960800357283736526695376592379235601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d80d73847bc116e1
  have hBridge2 : q11EdgeS002G013082P02AtanP4 = N3.frac (101621639673316072225977359172760778520701052100731302417744662495939894150610191681) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_466b8189fa36ccfa
  have hBridge3 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23761468361 : Int) * (23761468361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (564607378670804026321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P02AtanDown ^ 2) = (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) := pow_two q11EdgeS002G013082P02AtanDown
  have hBridge10 : (q11EdgeS002G013082P02AtanDown ^ 2) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (101621639673316072225977359172760778520701052100731302417744662495939894150610191681 : Int) * (564607378670804026321 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (57376327592179969158969992604723565684286431809472092537359227495708960800357283736526695376592379235601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P02AtanP4 * (q11EdgeS002G013082P02AtanDown ^ 2)) = N3.frac (57376327592179969158969992604723565684286431809472092537359227495708960800357283736526695376592379235601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57376327592179969158969992604723565684286431809472092537359227495708960800357283736526695376592379235601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (57376327592179969158969992604723565684286431809472092537359227495708960800357283736526695376592379235601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P02AtanP4 * (q11EdgeS002G013082P02AtanDown ^ 2)) = q11EdgeS002G013082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P02AtanDown ^ 2) 4 q11EdgeS002G013082P02AtanP4 q11EdgeS002G013082P02AtanP5 q11EdgeS002G013082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9305ae9feb5031be : q11EdgeS002G013082P02AtanP6 = N3.frac (32395097919578057255313923290715037988283900169132881711316049700003409525458288088960804889383664409513148232224107064253921) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P02AtanP6_exact : (q11EdgeS002G013082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G013082P02AtanP6 := by
  have hBridge1 : q11EdgeS002G013082P02AtanP6 = N3.frac (32395097919578057255313923290715037988283900169132881711316049700003409525458288088960804889383664409513148232224107064253921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9305ae9feb5031be
  have hBridge2 : q11EdgeS002G013082P02AtanP5 = N3.frac (57376327592179969158969992604723565684286431809472092537359227495708960800357283736526695376592379235601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_d80d73847bc116e1
  have hBridge3 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23761468361 : Int) * (23761468361 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (564607378670804026321 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G013082P02AtanDown ^ 2) = (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanDown) := pow_two q11EdgeS002G013082P02AtanDown
  have hBridge10 : (q11EdgeS002G013082P02AtanDown ^ 2) = N3.frac (564607378670804026321) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57376327592179969158969992604723565684286431809472092537359227495708960800357283736526695376592379235601 : Int) * (564607378670804026321 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (32395097919578057255313923290715037988283900169132881711316049700003409525458288088960804889383664409513148232224107064253921 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G013082P02AtanP5 * (q11EdgeS002G013082P02AtanDown ^ 2)) = N3.frac (32395097919578057255313923290715037988283900169132881711316049700003409525458288088960804889383664409513148232224107064253921) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32395097919578057255313923290715037988283900169132881711316049700003409525458288088960804889383664409513148232224107064253921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (32395097919578057255313923290715037988283900169132881711316049700003409525458288088960804889383664409513148232224107064253921 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G013082P02AtanP5 * (q11EdgeS002G013082P02AtanDown ^ 2)) = q11EdgeS002G013082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G013082P02AtanDown ^ 2) 5 q11EdgeS002G013082P02AtanP5 q11EdgeS002G013082P02AtanP6 q11EdgeS002G013082P02AtanP5_exact hBridge19
def q11EdgeS002G013082P02AtanSeries : QI := ⟨((198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159 : Rat) / (45045 * 2 ^ 494)), ((198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G013082P02AtanShifted : QI := ⟨((198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159 : Rat) / (45045 * 2 ^ 494)), ((198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G013082P02AtanPositive : QI := ⟨((65237051495191645590767989736559615023831014783677124396629446662083901544960562057120529230175567856848357682589208338529457591968992639156988436218944855163946508563 : Rat) / (859165191650390625 * 2 ^ 494)), ((65237051495231713706685579213913895328427776558639546314813507755075052561865705575102545085665248809014612251415478124492877264984520401972373298208429307665015791341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G013082P02AtanValue : QI := ⟨((1632298640873 : Rat) / 1099511627776), ((1632298640875 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_b780e208edb17ce9 : q11EdgeS002G013082P02AtanSeries.lo = N3.frac (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_61fcf240bc2819c8 : q11EdgeS002G013082P02AtanSeries.hi = N3.frac (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P02AtanSeries_exact : atser q11EdgeS002G013082P02AtanRatio = q11EdgeS002G013082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G013082P02AtanRatio q11EdgeS002G013082P02AtanDown q11EdgeS002G013082P02AtanUp q11EdgeS002G013082P02AtanH0 q11EdgeS002G013082P02AtanP6 q11EdgeS002G013082P02AtanSeries
    q11EdgeS002G013082P02AtanDown_exact q11EdgeS002G013082P02AtanUp_exact q11EdgeS002G013082P02AtanH0_exact q11EdgeS002G013082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P02AtanDown = N3.frac (23761468361) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G013082P02AtanUp = N3.frac (95045873445) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G013082P02AtanH0 = N3.frac (8511837435133659640905191973444046513260991274803663710911315635259723286677375155085020011219990783790993300762504213) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0d95411d01766fe2
  have hBridge7 : q11EdgeS002G013082P02AtanP6 = N3.frac (32395097919578057255313923290715037988283900169132881711316049700003409525458288088960804889383664409513148232224107064253921) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9305ae9feb5031be
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (23761468361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23761468361 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G013082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (23761468361 : Int) * (8511837435133659640905191973444046513260991274803663710911315635259723286677375155085020011219990783790993300762504213 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (202253755908903843363511340477621863428663411111744311753703076944108530893999382562080171261655676019761278952831201032328704893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanH0) = N3.frac (202253755908903843363511340477621863428663411111744311753703076944108530893999382562080171261655676019761278952831201032328704893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23761468361 : Int) * (32395097919578057255313923290715037988283900169132881711316049700003409525458288088960804889383664409513148232224107064253921 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (769755094267550929941988287395106380225520982554533517588191850618134557031303136451065318748184046656888419133496200668746137911693481 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanP6) = N3.frac (769755094267550929941988287395106380225520982554533517588191850618134557031303136451065318748184046656888419133496200668746137911693481) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (769755094267550929941988287395106380225520982554533517588191850618134557031303136451065318748184046656888419133496200668746137911693481 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (769755094267550929941988287395106380225520982554533517588191850618134557031303136451065318748184046656888419133496200668746137911693481 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanP6) / (13 : Rat)) = N3.frac (769755094267550929941988287395106380225520982554533517588191850618134557031303136451065318748184046656888419133496200668746137911693481) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((202253755908903843363511340477621863428663411111744311753703076944108530893999382562080171261655676019761278952831201032328704893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (769755094267550929941988287395106380225520982554533517588191850618134557031303136451065318748184046656888419133496200668746137911693481 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanH0) - ((q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanP6) / (13 : Rat))) = N3.frac (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((202253755908903843363511340477621863428663411111744311753703076944108530893999382562080171261655676019761278952831201032328704893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (769755094267550929941988287395106380225520982554533517588191850618134557031303136451065318748184046656888419133496200668746137911693481 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (198664202451253508137522248611204930114508198774414879498061799895907670555517435848817523819879976960380384085347648804216816078718190395182948427333489 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanH0) + ((q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanP6) / (13 : Rat))) = N3.frac (198664202451253508137522248611204930114508198774414879498061799895907670555517435848817523819879976960380384085347648804216816078718190395182948427333489) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((95045873445 : Int) * 274877906944 - (23761468361 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G013082P02AtanUp - q11EdgeS002G013082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((198664202451253508137522248611204930114508198774414879498061799895907670555517435848817523819879976960380384085347648804216816078718190395182948427333489 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanH0) + ((q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P02AtanUp - q11EdgeS002G013082P02AtanDown)) = N3.frac (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G013082P02AtanSeries.lo = N3.frac (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b780e208edb17ce9
  have hBridge52 : q11EdgeS002G013082P02AtanSeries.hi = N3.frac (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_61fcf240bc2819c8
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanH0) - ((q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanP6) / (13 : Rat))) = q11EdgeS002G013082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanH0) + ((q11EdgeS002G013082P02AtanDown * q11EdgeS002G013082P02AtanP6) / (13 : Rat))) + (q11EdgeS002G013082P02AtanUp - q11EdgeS002G013082P02AtanDown)) = q11EdgeS002G013082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_30797d71ff7e4af4 : q11EdgeS002G013082P02AtanShifted.lo = N3.frac (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b802a52d963f64ec : q11EdgeS002G013082P02AtanShifted.hi = N3.frac (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P02AtanShifted_exact : atanS q11EdgeS002G013082P02AtanReduced = q11EdgeS002G013082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G013082P02AtanReduced q11EdgeS002G013082P02AtanRatio q11EdgeS002G013082P02AtanIndex q11EdgeS002G013082P02AtanSeries q11EdgeS002G013082P02AtanShifted
    q11EdgeS002G013082P02AtanIndex_exact q11EdgeS002G013082P02AtanRatio_exact q11EdgeS002G013082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P02AtanSeries.lo = N3.frac (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b780e208edb17ce9
  have hBridge5 : q11EdgeS002G013082P02AtanSeries.hi = N3.frac (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_61fcf240bc2819c8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G013082P02AtanSeries.lo) = N3.frac (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G013082P02AtanSeries.hi) = N3.frac (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G013082P02AtanShifted.lo = N3.frac (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_30797d71ff7e4af4
  have hBridge17 : q11EdgeS002G013082P02AtanShifted.hi = N3.frac (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b802a52d963f64ec
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G013082P02AtanSeries.lo) = q11EdgeS002G013082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G013082P02AtanSeries.hi) = q11EdgeS002G013082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G013082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8a30d89161adcf55 : q11EdgeS002G013082P02AtanPositive.lo = N3.frac (65237051495191645590767989736559615023831014783677124396629446662083901544960562057120529230175567856848357682589208338529457591968992639156988436218944855163946508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ca22cd9e0e194bc5 : q11EdgeS002G013082P02AtanPositive.hi = N3.frac (65237051495231713706685579213913895328427776558639546314813507755075052561865705575102545085665248809014612251415478124492877264984520401972373298208429307665015791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G013082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G013082P02AtanPositive_exact : atanP q11EdgeS002G013082P02AtanMagnitude = q11EdgeS002G013082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G013082P02AtanMagnitude q11EdgeS002G013082P02AtanReduced q11EdgeS002G013082P02AtanShifted q11EdgeS002G013082P02AtanPositive
    q11EdgeS002G013082P02AtanReduced_exact q11EdgeS002G013082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P02AtanMagnitude = N3.frac (148675361472649195949) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (1 : Int) * 12852051068750000000 < (148675361472649195949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135823310403899195948 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G013082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G013082P02AtanShifted.lo = N3.frac (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_30797d71ff7e4af4
  have hBridge24 : q11EdgeS002G013082P02AtanShifted.hi = N3.frac (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b802a52d963f64ec
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (198664202453348896959019567803831764733792369286412305103960055385531973020931317239733876425078586616662078793231459862505088717759218627526049046822769 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65237051495191645590767989736559615023831014783677124396629446662083901544960562057120529230175567856848357682589208338529457591968992639156988436218944855163946508563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P02AtanShifted.hi) = N3.frac (65237051495191645590767989736559615023831014783677124396629446662083901544960562057120529230175567856848357682589208338529457591968992639156988436218944855163946508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (198664202451248173734718974483260432135676550687199916637652696978630784385992652176337296889144371077721459169904316567472220950047555984447220391510159 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65237051495231713706685579213913895328427776558639546314813507755075052561865705575102545085665248809014612251415478124492877264984520401972373298208429307665015791341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P02AtanShifted.lo) = N3.frac (65237051495231713706685579213913895328427776558639546314813507755075052561865705575102545085665248809014612251415478124492877264984520401972373298208429307665015791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G013082P02AtanPositive.lo = N3.frac (65237051495191645590767989736559615023831014783677124396629446662083901544960562057120529230175567856848357682589208338529457591968992639156988436218944855163946508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a30d89161adcf55
  have hBridge46 : q11EdgeS002G013082P02AtanPositive.hi = N3.frac (65237051495231713706685579213913895328427776558639546314813507755075052561865705575102545085665248809014612251415478124492877264984520401972373298208429307665015791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ca22cd9e0e194bc5
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65237051495191645590767989736559615023831014783677124396629446662083901544960562057120529230175567856848357682589208338529457591968992639156988436218944855163946508563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65237051495191645590767989736559615023831014783677124396629446662083901544960562057120529230175567856848357682589208338529457591968992639156988436218944855163946508563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G013082P02AtanShifted.hi) = q11EdgeS002G013082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65237051495231713706685579213913895328427776558639546314813507755075052561865705575102545085665248809014612251415478124492877264984520401972373298208429307665015791341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65237051495231713706685579213913895328427776558639546314813507755075052561865705575102545085665248809014612251415478124492877264984520401972373298208429307665015791341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G013082P02AtanShifted.lo) = q11EdgeS002G013082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G013082P02AtanValue_exact : atanI q11EdgeS002G013082P02AtanArgument = q11EdgeS002G013082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G013082P02AtanArgument q11EdgeS002G013082P02AtanMagnitude q11EdgeS002G013082P02AtanPositive q11EdgeS002G013082P02AtanValue
    q11EdgeS002G013082P02AtanMagnitude_exact q11EdgeS002G013082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P02AtanArgument = N3.frac (148675361472649195949) (12852051068750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (12852051068750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12852051068749999999 rfl
  have hInt7 : (0 : Int) * 12852051068750000000 ≤ (148675361472649195949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148675361472649195949 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G013082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G013082P02AtanPositive.lo = N3.frac (65237051495191645590767989736559615023831014783677124396629446662083901544960562057120529230175567856848357682589208338529457591968992639156988436218944855163946508563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8a30d89161adcf55
  have hBridge10 : q11EdgeS002G013082P02AtanPositive.hi = N3.frac (65237051495231713706685579213913895328427776558639546314813507755075052561865705575102545085665248809014612251415478124492877264984520401972373298208429307665015791341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ca22cd9e0e194bc5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1632298640873 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65237051495191645590767989736559615023831014783677124396629446662083901544960562057120529230175567856848357682589208338529457591968992639156988436218944855163946508563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11585200564038765367857171972209265245951130977873228649154970911541045163196557036929229421692884362626347251530191806327577510891192194052936641691384978296052645888 rfl
  have hInt13 : (65237051495191645590767989736559615023831014783677124396629446662083901544960562057120529230175567856848357682589208338529457591968992639156988436218944855163946508563 : Int) * 1099511627776 < ((1632298640873 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 32358288013768694026700342782801102329813120064734154316610880727935476704033549950045516957211801837653154033583483608774126884256789309578888663908615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G013082P02AtanPositive.lo) = N3.frac (1632298640873) 1099511627776 := root129_rdn_cert (1632298640873 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1632298640875 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65237051495231713706685579213913895328427776558639546314813507755075052561865705575102545085665248809014612251415478124492877264984520401972373298208429307665015791341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11697071340697568089233484765361532157614404429123152016319278633276566539267830013254772330008352509715764081183197459950466132606664872388271500586226466087675887615 rfl
  have hInt17 : (65237051495231713706685579213913895328427776558639546314813507755075052561865705575102545085665248809014612251415478124492877264984520401972373298208429307665015791341 : Int) * 1099511627776 ≤ (1632298640875 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32246417237109891305324029989648835418149846613484230949446573006199955327962276973719974048896333690563737203930477955151238262541316631243553805013773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G013082P02AtanPositive.hi) = N3.frac (1632298640875) 1099511627776 := root129_rup_cert (1632298640875 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G013082P02AtanValue.lo = N3.frac (1632298640873) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G013082P02AtanValue.hi = N3.frac (1632298640875) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1632298640873 : Int) * 1099511627776 = (1632298640873 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G013082P02AtanPositive.lo) = q11EdgeS002G013082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1632298640875 : Int) * 1099511627776 = (1632298640875 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G013082P02AtanPositive.hi) = q11EdgeS002G013082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G013082P02 : EV := ⟨⟨((-478032925797 : Rat) / 1099511627776), ((-239016462897 : Rat) / 549755813888)⟩, ⟨((1411839234495 : Rat) / 2199023255552), ((1411839234497 : Rat) / 2199023255552)⟩, ⟨((1632298640873 : Rat) / 1099511627776), ((1632298640875 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G013082P02AtU_exact : edge q11EdgeS002G013082P02U q11EdgeS002G013082Y = q11EdgeS002G013082P02 := by
  refine q11Edge082_exact q11EdgeS002G013082P02U q11EdgeS002G013082Y q11EdgeS002G013082P02LogArgument q11EdgeS002G013082P02AtanArgument q11EdgeS002G013082P02LogValue q11EdgeS002G013082P02AtanValue q11EdgeS002G013082P02
    q11EdgeS002G013082P02LogArgument_exact q11EdgeS002G013082P02AtanArgument_exact q11EdgeS002G013082P02LogValue_exact q11EdgeS002G013082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G013082P02U = N3.frac (148675361472649195949) (78528165991004005000) := rfl
  have hBridge5 : q11EdgeS002G013082Y = N3.frac (2570410213750000) (15705633198200801) := rfl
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
  have hInt17 : 0 < (78528165991004005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78528165991004004999 rfl
  have hInt18 : (0 : Int) * 78528165991004005000 ≤ (148675361472649195949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148675361472649195949 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G013082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15705633198200801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15705633198200800 rfl
  have hInt22 : (0 : Int) * 15705633198200801 ≤ (2570410213750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2570410213750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G013082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G013082P02LogValue.lo = N3.frac (1411839234495) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G013082P02LogValue.hi = N3.frac (1411839234497) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1411839234495 : Int) * (2199023255552 : Int) = (1411839234495 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P02LogValue.lo) = N3.frac (1411839234495) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1411839234497 : Int) * (2199023255552 : Int) = (1411839234497 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P02LogValue.hi) = N3.frac (1411839234497) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G013082P02AtanValue.lo = N3.frac (1632298640873) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G013082P02AtanValue.hi = N3.frac (1632298640875) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1411839234495 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-787184021057 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P02LogValue.lo) - (1 : Rat)) = N3.frac (-787184021057) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (148675361472649195949 : Int) * (-787184021057 : Int) * (172685263230065475420170485760000 : Int) = (-117034868876142971193491735098093 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P02LogValue.lo) - (1 : Rat))) = N3.frac (-117034868876142971193491735098093) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2570410213750000 : Int) * (1632298640873 : Int) * (1079282895187909221376065536 : Int) = (262229818649387651037734375 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G013082Y * q11EdgeS002G013082P02AtanValue.lo) = N3.frac (262229818649387651037734375) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172685263230065475420170485760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-117034868876142971193491735098093 : Int) * 1079282895187909221376065536 + (262229818649387651037734375 : Int) * 172685263230065475420170485760000) * (172685263230065475420170485760000 : Int) = (-75078097892240947027454235098093 : Int) * 172685263230065475420170485760000 * 1079282895187909221376065536 := rfl
  have hBridge57 : ((q11EdgeS002G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P02AtanValue.lo)) = N3.frac (-75078097892240947027454235098093) (172685263230065475420170485760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1411839234497 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-787184021055 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P02LogValue.hi) - (1 : Rat)) = N3.frac (-787184021055) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78528165991004005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2031591332118417357884358656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (148675361472649195949 : Int) * (-787184021055 : Int) * (2031591332118417357884358656000 : Int) = (-1376880810304066123182899255367 : Int) * 78528165991004005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1376880810304066123182899255367) (2031591332118417357884358656000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15705633198200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2570410213750000 : Int) * (1632298640875 : Int) * (1079282895187909221376065536 : Int) = (262229818649708952314453125 : Int) * 15705633198200801 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G013082Y * q11EdgeS002G013082P02AtanValue.hi) = N3.frac (262229818649708952314453125) (1079282895187909221376065536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2031591332118417357884358656000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1079282895187909221376065536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (34537052646013095084034097152000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1376880810304066123182899255367 : Int) * 1079282895187909221376065536 + (262229818649708952314453125 : Int) * 2031591332118417357884358656000) * (34537052646013095084034097152000 : Int) = (-15015619578378437620046787341239 : Int) * 2031591332118417357884358656000 * 1079282895187909221376065536 := rfl
  have hBridge77 : ((q11EdgeS002G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P02AtanValue.hi)) = N3.frac (-15015619578378437620046787341239) (34537052646013095084034097152000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172685263230065475420170485760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-478032925797 : Int) * 172685263230065475420170485760000 ≤ (-75078097892240947027454235098093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69583644425890622350299687288832 rfl
  have hInt80 : (-75078097892240947027454235098093 : Int) * 1099511627776 < ((-478032925797 : Int)+1) * 172685263230065475420170485760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103101618804174853069870798471167 rfl
  have hBridge81 : (rdn ((q11EdgeS002G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P02AtanValue.lo))) = N3.frac (-478032925797) 1099511627776 := root129_rdn_cert (-478032925797 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (34537052646013095084034097152000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-478032925794 : Int)-1) * 34537052646013095084034097152000 < (-15015619578378437620046787341239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21535522747032294266832773185535 rfl
  have hInt84 : (-15015619578378437620046787341239 : Int) * 1099511627776 ≤ (-478032925794 : Int) * 34537052646013095084034097152000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13001529898980800817201323966464 rfl
  have hBridge85 : (rup ((q11EdgeS002G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P02AtanValue.hi))) = N3.frac (-478032925794) 1099511627776 := root129_rup_cert (-478032925794 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G013082P02.g.lo = N3.frac (-478032925797) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-478032925797 : Int) * 1099511627776 = (-478032925797 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P02AtanValue.lo))) = q11EdgeS002G013082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G013082P02.g.hi = N3.frac (-239016462897) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-478032925794 : Int) * 549755813888 = (-239016462897 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G013082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS002G013082Y * q11EdgeS002G013082P02AtanValue.hi))) = q11EdgeS002G013082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G013082P02.l.lo = N3.frac (1411839234495) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1411839234495 : Int) * 2199023255552 = (1411839234495 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P02LogValue.lo) = q11EdgeS002G013082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G013082P02.l.hi = N3.frac (1411839234497) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1411839234497 : Int) * 2199023255552 = (1411839234497 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G013082P02LogValue.hi) = q11EdgeS002G013082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G013082P02.a.lo = N3.frac (1632298640873) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1632298640873 : Int) * 1099511627776 = (1632298640873 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G013082P02AtanValue.lo = q11EdgeS002G013082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G013082P02.a.hi = N3.frac (1632298640875) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1632298640875 : Int) * 1099511627776 = (1632298640875 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G013082P02AtanValue.hi = q11EdgeS002G013082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G013082P02_exact : edge (q11EdgeS002G013082X - pinnedEdge 2) q11EdgeS002G013082Y = q11EdgeS002G013082P02 := by
  rw [q11EdgeS002G013082P02U_exact]
  exact q11EdgeS002G013082P02AtU_exact

end Li2Lean.P0.Q11Data
end
