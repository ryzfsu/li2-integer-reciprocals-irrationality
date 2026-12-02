/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G037.Coordinates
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
def q11EdgeS001G037082P08U : Rat := ((89956325385011902711 : Rat) / 78401692340371445000)
def q11EdgeS001G037082P08LogArgument : Rat := ((8205500031628972371863921879144529149521 : Rat) / 6146825361834258508822600571388025000000)
def q11EdgeS001G037082P08AtanArgument : Rat := ((89956325385011902711 : Rat) / 10647044418750000000)
theorem q11EdgeS001G037082P08U_exact : q11EdgeS001G037082X - pinnedEdge 8 = q11EdgeS001G037082P08U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 32 - (40 : Int) * 78401692340371445000) * (78401692340371445000 : Int) = (89956325385011902711 : Int) * 78401692340371445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G037082X - pinnedEdge 8) = N3.frac (89956325385011902711) (78401692340371445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082P08U = N3.frac (89956325385011902711) (78401692340371445000) := rfl
  have hInt9 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (89956325385011902711 : Int) * 78401692340371445000 = (89956325385011902711 : Int) * 78401692340371445000 := rfl
  have hBridge12 : (q11EdgeS001G037082X - pinnedEdge 8) = q11EdgeS001G037082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082P08LogArgument_exact : q11EdgeS001G037082P08U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082P08LogArgument := by
  have hBridge1 : q11EdgeS001G037082P08U = N3.frac (89956325385011902711) (78401692340371445000) := rfl
  have hInt2 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (89956325385011902711 : Int) * (89956325385011902711 : Int) * (6146825361834258508822600571388025000000 : Int) = (8092140476774136846512359379144529149521 : Int) * 78401692340371445000 * 78401692340371445000 := rfl
  have hBridge6 : (q11EdgeS001G037082P08U * q11EdgeS001G037082P08U) = N3.frac (8092140476774136846512359379144529149521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08U ^ 2) = (q11EdgeS001G037082P08U * q11EdgeS001G037082P08U) := pow_two q11EdgeS001G037082P08U
  have hBridge8 : (q11EdgeS001G037082P08U ^ 2) = N3.frac (8092140476774136846512359379144529149521) (6146825361834258508822600571388025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt10 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129408883750000 : Int) * (2129408883750000 : Int) * (245873014473370340352904022855521 : Int) = (4534382194193421014062500000000 : Int) * 15680338468074289 * 15680338468074289 := rfl
  have hBridge14 : (q11EdgeS001G037082Y * q11EdgeS001G037082Y) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G037082Y ^ 2) = (q11EdgeS001G037082Y * q11EdgeS001G037082Y) := pow_two q11EdgeS001G037082Y
  have hBridge16 : (q11EdgeS001G037082Y ^ 2) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := hBridge15.trans hBridge14
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((8092140476774136846512359379144529149521 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 6146825361834258508822600571388025000000) * (6146825361834258508822600571388025000000 : Int) = (8205500031628972371863921879144529149521 : Int) * 6146825361834258508822600571388025000000 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082P08U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (8205500031628972371863921879144529149521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082P08LogArgument = N3.frac (8205500031628972371863921879144529149521) (6146825361834258508822600571388025000000) := rfl
  have hInt23 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8205500031628972371863921879144529149521 : Int) * 6146825361834258508822600571388025000000 = (8205500031628972371863921879144529149521 : Int) * 6146825361834258508822600571388025000000 := rfl
  have hBridge26 : ((q11EdgeS001G037082P08U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082P08AtanArgument_exact : q11EdgeS001G037082P08U / q11EdgeS001G037082Y = q11EdgeS001G037082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G037082P08U = N3.frac (89956325385011902711) (78401692340371445000) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (89956325385011902711 : Int) * 15680338468074289 * (10647044418750000000 : Int) = (89956325385011902711 : Int) * 78401692340371445000 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082P08U / q11EdgeS001G037082Y) = N3.frac (89956325385011902711) (10647044418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082P08AtanArgument = N3.frac (89956325385011902711) (10647044418750000000) := rfl
  have hInt10 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89956325385011902711 : Int) * 10647044418750000000 = (89956325385011902711 : Int) * 10647044418750000000 := rfl
  have hBridge13 : (q11EdgeS001G037082P08U / q11EdgeS001G037082Y) = q11EdgeS001G037082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082P08LogK : Int := 1
def q11EdgeS001G037082P08LogDown : Rat := ((366939117569 : Rat) / 549755813888)
def q11EdgeS001G037082P08LogUp : Rat := ((733878235139 : Rat) / 1099511627776)
def q11EdgeS001G037082P08LogY : Rat := ((-182816696319 : Rat) / 916694931457)
theorem q11EdgeS001G037082P08LogK_exact : logRed q11EdgeS001G037082P08LogArgument = q11EdgeS001G037082P08LogK := by
  have hBridge1 : q11EdgeS001G037082P08LogArgument = N3.frac (8205500031628972371863921879144529149521) (6146825361834258508822600571388025000000) := rfl
  have hInt2 : (6146825361834258508822600571388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1301345764621276470005187558806207632881 : Int) * 8205500031628972371863921879144529149521 + (-1737188236884228154668871770375980190461 : Int) * 6146825361834258508822600571388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082P08LogArgument.num = (8205500031628972371863921879144529149521 : Int) ∧ q11EdgeS001G037082P08LogArgument.den = (6146825361834258508822600571388025000000 : Nat) := N3.canonical hInt2 (1301345764621276470005187558806207632881) (-1737188236884228154668871770375980190461) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 8205500031628972371863921879144529149521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (8205500031628972371863921879144529149521 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 8205500031628972371863921879144529149521 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6146825361834258508822600571388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6146825361834258508822600571388025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6146825361834258508822600571388025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8205500031628972371863921879144529149521 : Int) * 1 * (6146825361834258508822600571388025000000 : Int) = (8205500031628972371863921879144529149521 : Int) * 6146825361834258508822600571388025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082P08LogArgument / pow2z (0 : Int)) = N3.frac (8205500031628972371863921879144529149521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt41 : (4 : Int) * 6146825361834258508822600571388025000000 < (8205500031628972371863921879144529149521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29198647549883080301363351881487448562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G037082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (132 : Int) - 132 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G037082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 8205500031628972371863921879144529149521 : Int) - (Nat.log2 6146825361834258508822600571388025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G037082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G037082P08LogDown_exact : rdn (q11EdgeS001G037082P08LogArgument / pow2z q11EdgeS001G037082P08LogK) = q11EdgeS001G037082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G037082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P08LogArgument = N3.frac (8205500031628972371863921879144529149521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12293650723668517017645201142776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8205500031628972371863921879144529149521 : Int) * 1 * (12293650723668517017645201142776050000000 : Int) = (8205500031628972371863921879144529149521 : Int) * 6146825361834258508822600571388025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P08LogArgument / pow2z q11EdgeS001G037082P08LogK) = N3.frac (8205500031628972371863921879144529149521) (12293650723668517017645201142776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12293650723668517017645201142776050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733878235138 : Int) * 12293650723668517017645201142776050000000 ≤ (8205500031628972371863921879144529149521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3543103627052909189993659580070700695296 rfl
  have hInt18 : (8205500031628972371863921879144529149521 : Int) * 1099511627776 < ((733878235138 : Int)+1) * 12293650723668517017645201142776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8750547096615607827651541562705349304703 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082P08LogArgument / pow2z q11EdgeS001G037082P08LogK)) = N3.frac (733878235138) 1099511627776 := root129_rdn_cert (733878235138 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P08LogDown = N3.frac (366939117569) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733878235138 : Int) * 549755813888 = (366939117569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082P08LogArgument / pow2z q11EdgeS001G037082P08LogK)) = q11EdgeS001G037082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P08LogUp_exact : rup (q11EdgeS001G037082P08LogArgument / pow2z q11EdgeS001G037082P08LogK) = q11EdgeS001G037082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G037082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P08LogArgument = N3.frac (8205500031628972371863921879144529149521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12293650723668517017645201142776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8205500031628972371863921879144529149521 : Int) * 1 * (12293650723668517017645201142776050000000 : Int) = (8205500031628972371863921879144529149521 : Int) * 6146825361834258508822600571388025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P08LogArgument / pow2z q11EdgeS001G037082P08LogK) = N3.frac (8205500031628972371863921879144529149521) (12293650723668517017645201142776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12293650723668517017645201142776050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733878235139 : Int)-1) * 12293650723668517017645201142776050000000 < (8205500031628972371863921879144529149521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3543103627052909189993659580070700695295 rfl
  have hInt18 : (8205500031628972371863921879144529149521 : Int) * 1099511627776 ≤ (733878235139 : Int) * 12293650723668517017645201142776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8750547096615607827651541562705349304704 rfl
  have hBridge19 : (rup (q11EdgeS001G037082P08LogArgument / pow2z q11EdgeS001G037082P08LogK)) = N3.frac (733878235139) 1099511627776 := root129_rup_cert (733878235139 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P08LogUp = N3.frac (733878235139) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733878235139 : Int) * 1099511627776 = (733878235139 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082P08LogArgument / pow2z q11EdgeS001G037082P08LogK)) = q11EdgeS001G037082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P08LogY_exact : logCoordinate q11EdgeS001G037082P08LogDown = q11EdgeS001G037082P08LogY := by
  have hBridge1 : q11EdgeS001G037082P08LogDown = N3.frac (366939117569) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((366939117569 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-182816696319 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082P08LogDown - (1 : Rat)) = N3.frac (-182816696319) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((366939117569 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (916694931457 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082P08LogDown + (1 : Rat)) = N3.frac (916694931457) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-182816696319 : Int) * 549755813888 * (916694931457 : Int) = (-182816696319 : Int) * 549755813888 * (916694931457 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082P08LogDown - (1 : Rat)) / (q11EdgeS001G037082P08LogDown + (1 : Rat))) = N3.frac (-182816696319) (916694931457) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082P08LogDown = ((q11EdgeS001G037082P08LogDown - (1 : Rat)) / (q11EdgeS001G037082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082P08LogDown = N3.frac (-182816696319) (916694931457) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hInt23 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-182816696319 : Int) * 916694931457 = (-182816696319 : Int) * 916694931457 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082P08LogDown = q11EdgeS001G037082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082P08LogH0 : Rat := ((163519066387291787695209316508730177698883200735238015533959762525967665025222541226287957459787612846943185739670348288268 : Rat) / 161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865)
def q11EdgeS001G037082P08LogH1 : Rat := ((196697144814662686056392095333258746201621766796864525663449670615232795199534427566420241543556769 : Rat) / 575944486109870718890386976990236333935568993226438848724819109401285041461731060187438328670209155)
def q11EdgeS001G037082P08LogH2 : Rat := ((47031469112937045619421867626822734343513019275976085447808776432444695648 : Rat) / 228459756711330470016402358004551810995680650212546979347473756550596628865)
def q11EdgeS001G037082P08LogH3 : Rat := ((8015797959062052337978430316830916546021813937975 : Rat) / 54373845079204545408709767859432345457345537433677)
def q11EdgeS001G037082P08LogH4 : Rat := ((9544423071025434422919188 : Rat) / 83192630138536438886142051)
def q11EdgeS001G037082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P08LogP1 : Rat := ((33421944452993468149761 : Rat) / 840329597358953928142849)
def q11EdgeS001G037082P08LogP2 : Rat := ((1117026371018980854937273697116533544724357121 : Rat) / 706153832197461628684542439732887603342149836801)
def q11EdgeS001G037082P08LogP3 : Rat := ((37333193324725250893415502671515871944160135850952040503750074798081 : Rat) / 593401965483975246795850280531303405183586104448173972331100666365186049)
def q11EdgeS001G037082P08LogP4 : Rat := ((1247747913551833872018480813901819086410929932060802229105328824541916415388226886743408641 : Rat) / 498653234727160795576092620770767388688804323139773894999843384763017351914918666828950933913601)
def q11EdgeS001G037082P08LogP5 : Rat := ((41702161458067887504378231454256995492364605809889087925447936255337000230435435733095954050314257213336609484801 : Rat) / 419033071960014973687109786634156450722335891804536403977548847979269215311003836856180249190859419634201303533351989249)
def q11EdgeS001G037082P08LogP6 : Rat := ((1393767323821310032601095348647081015667810355127779951062019465841828717380649853324403597232676179830417254793367929552202252921282561 : Rat) / 352125892640244950154267060137257556526253181722965199654139130705355767622624506681160892762473130799008571605218311466103500208978118384230401)
theorem q11EdgeS001G037082P08LogH6_exact : hsum (q11EdgeS001G037082P08LogY ^ 2) 6 0 = q11EdgeS001G037082P08LogH6 := by
  have hBridge1 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hInt2 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182816696319 : Int) * (-182816696319 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 916694931457 * 916694931457 := rfl
  have hBridge6 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08LogY ^ 2) = (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) := pow_two q11EdgeS001G037082P08LogY
  have hBridge8 : (q11EdgeS001G037082P08LogY ^ 2) = N3.frac (33421944452993468149761) (840329597358953928142849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082P08LogH5_exact : hsum (q11EdgeS001G037082P08LogY ^ 2) 5 1 = q11EdgeS001G037082P08LogH5 := by
  have hBridge1 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hInt2 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182816696319 : Int) * (-182816696319 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 916694931457 * 916694931457 := rfl
  have hBridge6 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08LogY ^ 2) = (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) := pow_two q11EdgeS001G037082P08LogY
  have hBridge8 : (q11EdgeS001G037082P08LogY ^ 2) = N3.frac (33421944452993468149761) (840329597358953928142849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33421944452993468149761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 840329597358953928142849 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH6)) = q11EdgeS001G037082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P08LogY ^ 2) 5 0 q11EdgeS001G037082P08LogH6 q11EdgeS001G037082P08LogH5 q11EdgeS001G037082P08LogH6_exact hBridge32
theorem q11EdgeS001G037082P08LogH4_exact : hsum (q11EdgeS001G037082P08LogY ^ 2) 4 2 = q11EdgeS001G037082P08LogH4 := by
  have hBridge1 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hInt2 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182816696319 : Int) * (-182816696319 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 916694931457 * 916694931457 := rfl
  have hBridge6 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08LogY ^ 2) = (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) := pow_two q11EdgeS001G037082P08LogY
  have hBridge8 : (q11EdgeS001G037082P08LogY ^ 2) = N3.frac (33421944452993468149761) (840329597358953928142849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P08LogH4 = N3.frac (9544423071025434422919188) (83192630138536438886142051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9243625570948493209571339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33421944452993468149761 : Int) * (1 : Int) * (9243625570948493209571339 : Int) = (33421944452993468149761 : Int) * 840329597358953928142849 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH5) = N3.frac (33421944452993468149761) (9243625570948493209571339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9243625570948493209571339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83192630138536438886142051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9243625570948493209571339 + (33421944452993468149761 : Int) * 9) * (83192630138536438886142051 : Int) = (9544423071025434422919188 : Int) * 9 * 9243625570948493209571339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH5)) = N3.frac (9544423071025434422919188) (83192630138536438886142051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83192630138536438886142051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83192630138536438886142051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9544423071025434422919188 : Int) * 83192630138536438886142051 = (9544423071025434422919188 : Int) * 83192630138536438886142051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH5)) = q11EdgeS001G037082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P08LogY ^ 2) 4 1 q11EdgeS001G037082P08LogH5 q11EdgeS001G037082P08LogH4 q11EdgeS001G037082P08LogH5_exact hBridge32
theorem q11EdgeS001G037082P08LogH3_exact : hsum (q11EdgeS001G037082P08LogY ^ 2) 3 3 = q11EdgeS001G037082P08LogH3 := by
  have hBridge1 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hInt2 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182816696319 : Int) * (-182816696319 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 916694931457 * 916694931457 := rfl
  have hBridge6 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08LogY ^ 2) = (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) := pow_two q11EdgeS001G037082P08LogY
  have hBridge8 : (q11EdgeS001G037082P08LogY ^ 2) = N3.frac (33421944452993468149761) (840329597358953928142849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P08LogH3 = N3.frac (8015797959062052337978430316830916546021813937975) (54373845079204545408709767859432345457345537433677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P08LogH4 = N3.frac (9544423071025434422919188) (83192630138536438886142051) := rfl
  have hInt19 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83192630138536438886142051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7767692154172077915529966837061763636763648204811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33421944452993468149761 : Int) * (9544423071025434422919188 : Int) * (7767692154172077915529966837061763636763648204811 : Int) = (35443686412853488921209068538450415608309390452 : Int) * 840329597358953928142849 * 83192630138536438886142051 := rfl
  have hBridge23 : ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH4) = N3.frac (35443686412853488921209068538450415608309390452) (7767692154172077915529966837061763636763648204811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7767692154172077915529966837061763636763648204811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54373845079204545408709767859432345457345537433677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7767692154172077915529966837061763636763648204811 + (35443686412853488921209068538450415608309390452 : Int) * 7) * (54373845079204545408709767859432345457345537433677 : Int) = (8015797959062052337978430316830916546021813937975 : Int) * 7 * 7767692154172077915529966837061763636763648204811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH4)) = N3.frac (8015797959062052337978430316830916546021813937975) (54373845079204545408709767859432345457345537433677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54373845079204545408709767859432345457345537433677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54373845079204545408709767859432345457345537433677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8015797959062052337978430316830916546021813937975 : Int) * 54373845079204545408709767859432345457345537433677 = (8015797959062052337978430316830916546021813937975 : Int) * 54373845079204545408709767859432345457345537433677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH4)) = q11EdgeS001G037082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P08LogY ^ 2) 3 2 q11EdgeS001G037082P08LogH4 q11EdgeS001G037082P08LogH3 q11EdgeS001G037082P08LogH4_exact hBridge32
theorem q11EdgeS001G037082P08LogH2_exact : hsum (q11EdgeS001G037082P08LogY ^ 2) 2 4 = q11EdgeS001G037082P08LogH2 := by
  have hBridge1 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hInt2 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182816696319 : Int) * (-182816696319 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 916694931457 * 916694931457 := rfl
  have hBridge6 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08LogY ^ 2) = (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) := pow_two q11EdgeS001G037082P08LogY
  have hBridge8 : (q11EdgeS001G037082P08LogY ^ 2) = N3.frac (33421944452993468149761) (840329597358953928142849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P08LogH2 = N3.frac (47031469112937045619421867626822734343513019275976085447808776432444695648) (228459756711330470016402358004551810995680650212546979347473756550596628865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P08LogH3 = N3.frac (8015797959062052337978430316830916546021813937975) (54373845079204545408709767859432345457345537433677) := rfl
  have hInt19 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54373845079204545408709767859432345457345537433677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45691951342266094003280471600910362199136130042509395869494751310119325773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33421944452993468149761 : Int) * (8015797959062052337978430316830916546021813937975 : Int) * (45691951342266094003280471600910362199136130042509395869494751310119325773 : Int) = (267903554134190323228279205182474428875377846693337915662805024465073975 : Int) * 840329597358953928142849 * 54373845079204545408709767859432345457345537433677 := rfl
  have hBridge23 : ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH3) = N3.frac (267903554134190323228279205182474428875377846693337915662805024465073975) (45691951342266094003280471600910362199136130042509395869494751310119325773) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45691951342266094003280471600910362199136130042509395869494751310119325773 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (228459756711330470016402358004551810995680650212546979347473756550596628865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 45691951342266094003280471600910362199136130042509395869494751310119325773 + (267903554134190323228279205182474428875377846693337915662805024465073975 : Int) * 5) * (228459756711330470016402358004551810995680650212546979347473756550596628865 : Int) = (47031469112937045619421867626822734343513019275976085447808776432444695648 : Int) * 5 * 45691951342266094003280471600910362199136130042509395869494751310119325773 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH3)) = N3.frac (47031469112937045619421867626822734343513019275976085447808776432444695648) (228459756711330470016402358004551810995680650212546979347473756550596628865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (228459756711330470016402358004551810995680650212546979347473756550596628865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (228459756711330470016402358004551810995680650212546979347473756550596628865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47031469112937045619421867626822734343513019275976085447808776432444695648 : Int) * 228459756711330470016402358004551810995680650212546979347473756550596628865 = (47031469112937045619421867626822734343513019275976085447808776432444695648 : Int) * 228459756711330470016402358004551810995680650212546979347473756550596628865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH3)) = q11EdgeS001G037082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P08LogY ^ 2) 2 3 q11EdgeS001G037082P08LogH3 q11EdgeS001G037082P08LogH2 q11EdgeS001G037082P08LogH3_exact hBridge32
theorem q11EdgeS001G037082P08LogH1_exact : hsum (q11EdgeS001G037082P08LogY ^ 2) 1 5 = q11EdgeS001G037082P08LogH1 := by
  have hBridge1 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hInt2 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182816696319 : Int) * (-182816696319 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 916694931457 * 916694931457 := rfl
  have hBridge6 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08LogY ^ 2) = (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) := pow_two q11EdgeS001G037082P08LogY
  have hBridge8 : (q11EdgeS001G037082P08LogY ^ 2) = N3.frac (33421944452993468149761) (840329597358953928142849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P08LogH1 = N3.frac (196697144814662686056392095333258746201621766796864525663449670615232795199534427566420241543556769) (575944486109870718890386976990236333935568993226438848724819109401285041461731060187438328670209155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P08LogH2 = N3.frac (47031469112937045619421867626822734343513019275976085447808776432444695648) (228459756711330470016402358004551810995680650212546979347473756550596628865) := rfl
  have hInt19 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (228459756711330470016402358004551810995680650212546979347473756550596628865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (191981495369956906296795658996745444645189664408812949574939703133761680487243686729146109556736385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33421944452993468149761 : Int) * (47031469112937045619421867626822734343513019275976085447808776432444695648 : Int) * (191981495369956906296795658996745444645189664408812949574939703133761680487243686729146109556736385 : Int) = (1571883148235259919865478778837767185477367462683858696169989160490371570763580279091377328940128 : Int) * 840329597358953928142849 * 228459756711330470016402358004551810995680650212546979347473756550596628865 := rfl
  have hBridge23 : ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH2) = N3.frac (1571883148235259919865478778837767185477367462683858696169989160490371570763580279091377328940128) (191981495369956906296795658996745444645189664408812949574939703133761680487243686729146109556736385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (191981495369956906296795658996745444645189664408812949574939703133761680487243686729146109556736385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (575944486109870718890386976990236333935568993226438848724819109401285041461731060187438328670209155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 191981495369956906296795658996745444645189664408812949574939703133761680487243686729146109556736385 + (1571883148235259919865478778837767185477367462683858696169989160490371570763580279091377328940128 : Int) * 3) * (575944486109870718890386976990236333935568993226438848724819109401285041461731060187438328670209155 : Int) = (196697144814662686056392095333258746201621766796864525663449670615232795199534427566420241543556769 : Int) * 3 * 191981495369956906296795658996745444645189664408812949574939703133761680487243686729146109556736385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH2)) = N3.frac (196697144814662686056392095333258746201621766796864525663449670615232795199534427566420241543556769) (575944486109870718890386976990236333935568993226438848724819109401285041461731060187438328670209155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (575944486109870718890386976990236333935568993226438848724819109401285041461731060187438328670209155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (575944486109870718890386976990236333935568993226438848724819109401285041461731060187438328670209155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (196697144814662686056392095333258746201621766796864525663449670615232795199534427566420241543556769 : Int) * 575944486109870718890386976990236333935568993226438848724819109401285041461731060187438328670209155 = (196697144814662686056392095333258746201621766796864525663449670615232795199534427566420241543556769 : Int) * 575944486109870718890386976990236333935568993226438848724819109401285041461731060187438328670209155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH2)) = q11EdgeS001G037082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P08LogY ^ 2) 1 4 q11EdgeS001G037082P08LogH2 q11EdgeS001G037082P08LogH1 q11EdgeS001G037082P08LogH2_exact hBridge32
theorem q11EdgeS001G037082P08LogH0_exact : hsum (q11EdgeS001G037082P08LogY ^ 2) 0 6 = q11EdgeS001G037082P08LogH0 := by
  have hBridge1 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hInt2 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-182816696319 : Int) * (-182816696319 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 916694931457 * 916694931457 := rfl
  have hBridge6 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08LogY ^ 2) = (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) := pow_two q11EdgeS001G037082P08LogY
  have hBridge8 : (q11EdgeS001G037082P08LogY ^ 2) = N3.frac (33421944452993468149761) (840329597358953928142849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P08LogH0 = N3.frac (163519066387291787695209316508730177698883200735238015533959762525967665025222541226287957459787612846943185739670348288268) (161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P08LogH1 = N3.frac (196697144814662686056392095333258746201621766796864525663449670615232795199534427566420241543556769) (575944486109870718890386976990236333935568993226438848724819109401285041461731060187438328670209155) := rfl
  have hInt19 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (575944486109870718890386976990236333935568993226438848724819109401285041461731060187438328670209155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (33421944452993468149761 : Int) * (196697144814662686056392095333258746201621766796864525663449670615232795199534427566420241543556769 : Int) * (161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865 : Int) = (2191333682686022825672048654579944170783882390491500002603456053949017130486064036658561521306736287775683879329832427403 : Int) * 840329597358953928142849 * 575944486109870718890386976990236333935568993226438848724819109401285041461731060187438328670209155 := rfl
  have hBridge23 : ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH1) = N3.frac (2191333682686022825672048654579944170783882390491500002603456053949017130486064036658561521306736287775683879329832427403) (161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865 + (2191333682686022825672048654579944170783882390491500002603456053949017130486064036658561521306736287775683879329832427403 : Int) * 1) * (161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865 : Int) = (163519066387291787695209316508730177698883200735238015533959762525967665025222541226287957459787612846943185739670348288268 : Int) * 1 * 161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH1)) = N3.frac (163519066387291787695209316508730177698883200735238015533959762525967665025222541226287957459787612846943185739670348288268) (161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (163519066387291787695209316508730177698883200735238015533959762525967665025222541226287957459787612846943185739670348288268 : Int) * 161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865 = (163519066387291787695209316508730177698883200735238015533959762525967665025222541226287957459787612846943185739670348288268 : Int) * 161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P08LogY ^ 2) * q11EdgeS001G037082P08LogH1)) = q11EdgeS001G037082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P08LogY ^ 2) 0 5 q11EdgeS001G037082P08LogH1 q11EdgeS001G037082P08LogH0 q11EdgeS001G037082P08LogH1_exact hBridge32
theorem q11EdgeS001G037082P08LogP0_exact : (q11EdgeS001G037082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P08LogP0 := by
  have hBridge1 : q11EdgeS001G037082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082P08LogP1_exact : (q11EdgeS001G037082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P08LogP1 := by
  have hBridge1 : q11EdgeS001G037082P08LogP1 = N3.frac (33421944452993468149761) (840329597358953928142849) := rfl
  have hBridge2 : q11EdgeS001G037082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hInt4 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182816696319 : Int) * (-182816696319 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 916694931457 * 916694931457 := rfl
  have hBridge8 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P08LogY ^ 2) = (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) := pow_two q11EdgeS001G037082P08LogY
  have hBridge10 : (q11EdgeS001G037082P08LogY ^ 2) = N3.frac (33421944452993468149761) (840329597358953928142849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (33421944452993468149761 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 1 * 840329597358953928142849 := rfl
  have hBridge15 : (q11EdgeS001G037082P08LogP0 * (q11EdgeS001G037082P08LogY ^ 2)) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (33421944452993468149761 : Int) * 840329597358953928142849 = (33421944452993468149761 : Int) * 840329597358953928142849 := rfl
  have hBridge19 : (q11EdgeS001G037082P08LogP0 * (q11EdgeS001G037082P08LogY ^ 2)) = q11EdgeS001G037082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P08LogY ^ 2) 0 q11EdgeS001G037082P08LogP0 q11EdgeS001G037082P08LogP1 q11EdgeS001G037082P08LogP0_exact hBridge19
theorem q11EdgeS001G037082P08LogP2_exact : (q11EdgeS001G037082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P08LogP2 := by
  have hBridge1 : q11EdgeS001G037082P08LogP2 = N3.frac (1117026371018980854937273697116533544724357121) (706153832197461628684542439732887603342149836801) := rfl
  have hBridge2 : q11EdgeS001G037082P08LogP1 = N3.frac (33421944452993468149761) (840329597358953928142849) := rfl
  have hBridge3 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hInt4 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182816696319 : Int) * (-182816696319 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 916694931457 * 916694931457 := rfl
  have hBridge8 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P08LogY ^ 2) = (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) := pow_two q11EdgeS001G037082P08LogY
  have hBridge10 : (q11EdgeS001G037082P08LogY ^ 2) = N3.frac (33421944452993468149761) (840329597358953928142849) := hBridge9.trans hBridge8
  have hInt11 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (706153832197461628684542439732887603342149836801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (33421944452993468149761 : Int) * (33421944452993468149761 : Int) * (706153832197461628684542439732887603342149836801 : Int) = (1117026371018980854937273697116533544724357121 : Int) * 840329597358953928142849 * 840329597358953928142849 := rfl
  have hBridge15 : (q11EdgeS001G037082P08LogP1 * (q11EdgeS001G037082P08LogY ^ 2)) = N3.frac (1117026371018980854937273697116533544724357121) (706153832197461628684542439732887603342149836801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (706153832197461628684542439732887603342149836801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (706153832197461628684542439732887603342149836801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1117026371018980854937273697116533544724357121 : Int) * 706153832197461628684542439732887603342149836801 = (1117026371018980854937273697116533544724357121 : Int) * 706153832197461628684542439732887603342149836801 := rfl
  have hBridge19 : (q11EdgeS001G037082P08LogP1 * (q11EdgeS001G037082P08LogY ^ 2)) = q11EdgeS001G037082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P08LogY ^ 2) 1 q11EdgeS001G037082P08LogP1 q11EdgeS001G037082P08LogP2 q11EdgeS001G037082P08LogP1_exact hBridge19
theorem q11EdgeS001G037082P08LogP3_exact : (q11EdgeS001G037082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P08LogP3 := by
  have hBridge1 : q11EdgeS001G037082P08LogP3 = N3.frac (37333193324725250893415502671515871944160135850952040503750074798081) (593401965483975246795850280531303405183586104448173972331100666365186049) := rfl
  have hBridge2 : q11EdgeS001G037082P08LogP2 = N3.frac (1117026371018980854937273697116533544724357121) (706153832197461628684542439732887603342149836801) := rfl
  have hBridge3 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hInt4 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182816696319 : Int) * (-182816696319 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 916694931457 * 916694931457 := rfl
  have hBridge8 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P08LogY ^ 2) = (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) := pow_two q11EdgeS001G037082P08LogY
  have hBridge10 : (q11EdgeS001G037082P08LogY ^ 2) = N3.frac (33421944452993468149761) (840329597358953928142849) := hBridge9.trans hBridge8
  have hInt11 : (706153832197461628684542439732887603342149836801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (593401965483975246795850280531303405183586104448173972331100666365186049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1117026371018980854937273697116533544724357121 : Int) * (33421944452993468149761 : Int) * (593401965483975246795850280531303405183586104448173972331100666365186049 : Int) = (37333193324725250893415502671515871944160135850952040503750074798081 : Int) * 706153832197461628684542439732887603342149836801 * 840329597358953928142849 := rfl
  have hBridge15 : (q11EdgeS001G037082P08LogP2 * (q11EdgeS001G037082P08LogY ^ 2)) = N3.frac (37333193324725250893415502671515871944160135850952040503750074798081) (593401965483975246795850280531303405183586104448173972331100666365186049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (593401965483975246795850280531303405183586104448173972331100666365186049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (593401965483975246795850280531303405183586104448173972331100666365186049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37333193324725250893415502671515871944160135850952040503750074798081 : Int) * 593401965483975246795850280531303405183586104448173972331100666365186049 = (37333193324725250893415502671515871944160135850952040503750074798081 : Int) * 593401965483975246795850280531303405183586104448173972331100666365186049 := rfl
  have hBridge19 : (q11EdgeS001G037082P08LogP2 * (q11EdgeS001G037082P08LogY ^ 2)) = q11EdgeS001G037082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P08LogY ^ 2) 2 q11EdgeS001G037082P08LogP2 q11EdgeS001G037082P08LogP3 q11EdgeS001G037082P08LogP2_exact hBridge19
theorem q11EdgeS001G037082P08LogP4_exact : (q11EdgeS001G037082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P08LogP4 := by
  have hBridge1 : q11EdgeS001G037082P08LogP4 = N3.frac (1247747913551833872018480813901819086410929932060802229105328824541916415388226886743408641) (498653234727160795576092620770767388688804323139773894999843384763017351914918666828950933913601) := rfl
  have hBridge2 : q11EdgeS001G037082P08LogP3 = N3.frac (37333193324725250893415502671515871944160135850952040503750074798081) (593401965483975246795850280531303405183586104448173972331100666365186049) := rfl
  have hBridge3 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hInt4 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182816696319 : Int) * (-182816696319 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 916694931457 * 916694931457 := rfl
  have hBridge8 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P08LogY ^ 2) = (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) := pow_two q11EdgeS001G037082P08LogY
  have hBridge10 : (q11EdgeS001G037082P08LogY ^ 2) = N3.frac (33421944452993468149761) (840329597358953928142849) := hBridge9.trans hBridge8
  have hInt11 : (593401965483975246795850280531303405183586104448173972331100666365186049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (498653234727160795576092620770767388688804323139773894999843384763017351914918666828950933913601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37333193324725250893415502671515871944160135850952040503750074798081 : Int) * (33421944452993468149761 : Int) * (498653234727160795576092620770767388688804323139773894999843384763017351914918666828950933913601 : Int) = (1247747913551833872018480813901819086410929932060802229105328824541916415388226886743408641 : Int) * 593401965483975246795850280531303405183586104448173972331100666365186049 * 840329597358953928142849 := rfl
  have hBridge15 : (q11EdgeS001G037082P08LogP3 * (q11EdgeS001G037082P08LogY ^ 2)) = N3.frac (1247747913551833872018480813901819086410929932060802229105328824541916415388226886743408641) (498653234727160795576092620770767388688804323139773894999843384763017351914918666828950933913601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (498653234727160795576092620770767388688804323139773894999843384763017351914918666828950933913601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (498653234727160795576092620770767388688804323139773894999843384763017351914918666828950933913601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1247747913551833872018480813901819086410929932060802229105328824541916415388226886743408641 : Int) * 498653234727160795576092620770767388688804323139773894999843384763017351914918666828950933913601 = (1247747913551833872018480813901819086410929932060802229105328824541916415388226886743408641 : Int) * 498653234727160795576092620770767388688804323139773894999843384763017351914918666828950933913601 := rfl
  have hBridge19 : (q11EdgeS001G037082P08LogP3 * (q11EdgeS001G037082P08LogY ^ 2)) = q11EdgeS001G037082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P08LogY ^ 2) 3 q11EdgeS001G037082P08LogP3 q11EdgeS001G037082P08LogP4 q11EdgeS001G037082P08LogP3_exact hBridge19
theorem q11EdgeS001G037082P08LogP5_exact : (q11EdgeS001G037082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P08LogP5 := by
  have hBridge1 : q11EdgeS001G037082P08LogP5 = N3.frac (41702161458067887504378231454256995492364605809889087925447936255337000230435435733095954050314257213336609484801) (419033071960014973687109786634156450722335891804536403977548847979269215311003836856180249190859419634201303533351989249) := rfl
  have hBridge2 : q11EdgeS001G037082P08LogP4 = N3.frac (1247747913551833872018480813901819086410929932060802229105328824541916415388226886743408641) (498653234727160795576092620770767388688804323139773894999843384763017351914918666828950933913601) := rfl
  have hBridge3 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hInt4 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182816696319 : Int) * (-182816696319 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 916694931457 * 916694931457 := rfl
  have hBridge8 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P08LogY ^ 2) = (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) := pow_two q11EdgeS001G037082P08LogY
  have hBridge10 : (q11EdgeS001G037082P08LogY ^ 2) = N3.frac (33421944452993468149761) (840329597358953928142849) := hBridge9.trans hBridge8
  have hInt11 : (498653234727160795576092620770767388688804323139773894999843384763017351914918666828950933913601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (419033071960014973687109786634156450722335891804536403977548847979269215311003836856180249190859419634201303533351989249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1247747913551833872018480813901819086410929932060802229105328824541916415388226886743408641 : Int) * (33421944452993468149761 : Int) * (419033071960014973687109786634156450722335891804536403977548847979269215311003836856180249190859419634201303533351989249 : Int) = (41702161458067887504378231454256995492364605809889087925447936255337000230435435733095954050314257213336609484801 : Int) * 498653234727160795576092620770767388688804323139773894999843384763017351914918666828950933913601 * 840329597358953928142849 := rfl
  have hBridge15 : (q11EdgeS001G037082P08LogP4 * (q11EdgeS001G037082P08LogY ^ 2)) = N3.frac (41702161458067887504378231454256995492364605809889087925447936255337000230435435733095954050314257213336609484801) (419033071960014973687109786634156450722335891804536403977548847979269215311003836856180249190859419634201303533351989249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (419033071960014973687109786634156450722335891804536403977548847979269215311003836856180249190859419634201303533351989249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (419033071960014973687109786634156450722335891804536403977548847979269215311003836856180249190859419634201303533351989249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41702161458067887504378231454256995492364605809889087925447936255337000230435435733095954050314257213336609484801 : Int) * 419033071960014973687109786634156450722335891804536403977548847979269215311003836856180249190859419634201303533351989249 = (41702161458067887504378231454256995492364605809889087925447936255337000230435435733095954050314257213336609484801 : Int) * 419033071960014973687109786634156450722335891804536403977548847979269215311003836856180249190859419634201303533351989249 := rfl
  have hBridge19 : (q11EdgeS001G037082P08LogP4 * (q11EdgeS001G037082P08LogY ^ 2)) = q11EdgeS001G037082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P08LogY ^ 2) 4 q11EdgeS001G037082P08LogP4 q11EdgeS001G037082P08LogP5 q11EdgeS001G037082P08LogP4_exact hBridge19
theorem q11EdgeS001G037082P08LogP6_exact : (q11EdgeS001G037082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P08LogP6 := by
  have hBridge1 : q11EdgeS001G037082P08LogP6 = N3.frac (1393767323821310032601095348647081015667810355127779951062019465841828717380649853324403597232676179830417254793367929552202252921282561) (352125892640244950154267060137257556526253181722965199654139130705355767622624506681160892762473130799008571605218311466103500208978118384230401) := rfl
  have hBridge2 : q11EdgeS001G037082P08LogP5 = N3.frac (41702161458067887504378231454256995492364605809889087925447936255337000230435435733095954050314257213336609484801) (419033071960014973687109786634156450722335891804536403977548847979269215311003836856180249190859419634201303533351989249) := rfl
  have hBridge3 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hInt4 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-182816696319 : Int) * (-182816696319 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 916694931457 * 916694931457 := rfl
  have hBridge8 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P08LogY ^ 2) = (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) := pow_two q11EdgeS001G037082P08LogY
  have hBridge10 : (q11EdgeS001G037082P08LogY ^ 2) = N3.frac (33421944452993468149761) (840329597358953928142849) := hBridge9.trans hBridge8
  have hInt11 : (419033071960014973687109786634156450722335891804536403977548847979269215311003836856180249190859419634201303533351989249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (352125892640244950154267060137257556526253181722965199654139130705355767622624506681160892762473130799008571605218311466103500208978118384230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41702161458067887504378231454256995492364605809889087925447936255337000230435435733095954050314257213336609484801 : Int) * (33421944452993468149761 : Int) * (352125892640244950154267060137257556526253181722965199654139130705355767622624506681160892762473130799008571605218311466103500208978118384230401 : Int) = (1393767323821310032601095348647081015667810355127779951062019465841828717380649853324403597232676179830417254793367929552202252921282561 : Int) * 419033071960014973687109786634156450722335891804536403977548847979269215311003836856180249190859419634201303533351989249 * 840329597358953928142849 := rfl
  have hBridge15 : (q11EdgeS001G037082P08LogP5 * (q11EdgeS001G037082P08LogY ^ 2)) = N3.frac (1393767323821310032601095348647081015667810355127779951062019465841828717380649853324403597232676179830417254793367929552202252921282561) (352125892640244950154267060137257556526253181722965199654139130705355767622624506681160892762473130799008571605218311466103500208978118384230401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (352125892640244950154267060137257556526253181722965199654139130705355767622624506681160892762473130799008571605218311466103500208978118384230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (352125892640244950154267060137257556526253181722965199654139130705355767622624506681160892762473130799008571605218311466103500208978118384230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1393767323821310032601095348647081015667810355127779951062019465841828717380649853324403597232676179830417254793367929552202252921282561 : Int) * 352125892640244950154267060137257556526253181722965199654139130705355767622624506681160892762473130799008571605218311466103500208978118384230401 = (1393767323821310032601095348647081015667810355127779951062019465841828717380649853324403597232676179830417254793367929552202252921282561 : Int) * 352125892640244950154267060137257556526253181722965199654139130705355767622624506681160892762473130799008571605218311466103500208978118384230401 := rfl
  have hBridge19 : (q11EdgeS001G037082P08LogP5 * (q11EdgeS001G037082P08LogY ^ 2)) = q11EdgeS001G037082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P08LogY ^ 2) 5 q11EdgeS001G037082P08LogP5 q11EdgeS001G037082P08LogP6 q11EdgeS001G037082P08LogP5_exact hBridge19
def q11EdgeS001G037082P08LogPositive : QI := ⟨((317614732331 : Rat) / 1099511627776), ((317614735949 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082P08LogPositive_exact : logPos q11EdgeS001G037082P08LogArgument q11EdgeS001G037082P08LogK = q11EdgeS001G037082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082P08LogArgument q11EdgeS001G037082P08LogK q11EdgeS001G037082P08LogDown q11EdgeS001G037082P08LogUp q11EdgeS001G037082P08LogY q11EdgeS001G037082P08LogH0 q11EdgeS001G037082P08LogP6 q11EdgeS001G037082P08LogPositive
    q11EdgeS001G037082P08LogDown_exact q11EdgeS001G037082P08LogUp_exact q11EdgeS001G037082P08LogY_exact q11EdgeS001G037082P08LogH0_exact q11EdgeS001G037082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P08LogDown = N3.frac (366939117569) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G037082P08LogUp = N3.frac (733878235139) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G037082P08LogY = N3.frac (-182816696319) (916694931457) := rfl
  have hBridge7 : q11EdgeS001G037082P08LogH0 = N3.frac (163519066387291787695209316508730177698883200735238015533959762525967665025222541226287957459787612846943185739670348288268) (161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865) := rfl
  have hBridge8 : q11EdgeS001G037082P08LogP6 = N3.frac (1393767323821310032601095348647081015667810355127779951062019465841828717380649853324403597232676179830417254793367929552202252921282561) (352125892640244950154267060137257556526253181722965199654139130705355767622624506681160892762473130799008571605218311466103500208978118384230401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (366939117569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366939117568 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (916694931457 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916694931456 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-182816696319 : Int) * 1 < (0 : Int) * 916694931457 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182816696318 rfl
  have hBridge16 : q11EdgeS001G037082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G037082P08LogY) = N3.frac (182816696319) (916694931457) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-182816696319) (916694931457))
  have hInt18 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (147888314873761798855287524302867297797021547913525829751056255295611819920291272308424963101058041326111331122846769173755662523730305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-182816696319 : Int) * (163519066387291787695209316508730177698883200735238015533959762525967665025222541226287957459787612846943185739670348288268 : Int) * (147888314873761798855287524302867297797021547913525829751056255295611819920291272308424963101058041326111331122846769173755662523730305 : Int) = (-29894015502091923191917702547316078208687636334264725808056126537275186968529626794759743378572782672077555414815725454185252426485492 : Int) * 916694931457 * 161327732704605764869537267854150233528099318344746515531356306472018647894736477189629395938480876559167501860340515860865 := rfl
  have hBridge22 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogH0) = N3.frac (-29894015502091923191917702547316078208687636334264725808056126537275186968529626794759743378572782672077555414815725454185252426485492) (147888314873761798855287524302867297797021547913525829751056255295611819920291272308424963101058041326111331122846769173755662523730305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (147888314873761798855287524302867297797021547913525829751056255295611819920291272308424963101058041326111331122846769173755662523730305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147888314873761798855287524302867297797021547913525829751056255295611819920291272308424963101058041326111331122846769173755662523730305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-29894015502091923191917702547316078208687636334264725808056126537275186968529626794759743378572782672077555414815725454185252426485492 : Int) * (147888314873761798855287524302867297797021547913525829751056255295611819920291272308424963101058041326111331122846769173755662523730305 : Int) = (-59788031004183846383835405094632156417375272668529451616112253074550373937059253589519486757145565344155110829631450908370504852970984 : Int) * 1 * 147888314873761798855287524302867297797021547913525829751056255295611819920291272308424963101058041326111331122846769173755662523730305 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogH0)) = N3.frac (-59788031004183846383835405094632156417375272668529451616112253074550373937059253589519486757145565344155110829631450908370504852970984) (147888314873761798855287524302867297797021547913525829751056255295611819920291272308424963101058041326111331122846769173755662523730305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (352125892640244950154267060137257556526253181722965199654139130705355767622624506681160892762473130799008571605218311466103500208978118384230401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (322792021018084285341356224268596212791788963440561748859747390528287669463621391994535223144084234019601358191201076492941025302936981408244919034390624257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (182816696319 : Int) * (1393767323821310032601095348647081015667810355127779951062019465841828717380649853324403597232676179830417254793367929552202252921282561 : Int) * (322792021018084285341356224268596212791788963440561748859747390528287669463621391994535223144084234019601358191201076492941025302936981408244919034390624257 : Int) = (254803937578385770850782438020376837547132166677078891753961894221672194312991541362079385027077349951722424188616791872178744929977744566327592959 : Int) * 916694931457 * 352125892640244950154267060137257556526253181722965199654139130705355767622624506681160892762473130799008571605218311466103500208978118384230401 := rfl
  have hBridge32 : ((-q11EdgeS001G037082P08LogY) * q11EdgeS001G037082P08LogP6) = N3.frac (254803937578385770850782438020376837547132166677078891753961894221672194312991541362079385027077349951722424188616791872178744929977744566327592959) (322792021018084285341356224268596212791788963440561748859747390528287669463621391994535223144084234019601358191201076492941025302936981408244919034390624257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (916694931457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-182816696319 : Int) * (-182816696319 : Int) * (840329597358953928142849 : Int) = (33421944452993468149761 : Int) * 916694931457 * 916694931457 := rfl
  have hBridge37 : (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) = N3.frac (33421944452993468149761) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G037082P08LogY ^ 2) = (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogY) := pow_two q11EdgeS001G037082P08LogY
  have hBridge39 : (q11EdgeS001G037082P08LogY ^ 2) = N3.frac (33421944452993468149761) (840329597358953928142849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 840329597358953928142849 - (33421944452993468149761 : Int) * 1) * (840329597358953928142849 : Int) = (806907652905960459993088 : Int) * 1 * 840329597358953928142849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G037082P08LogY ^ 2)) = N3.frac (806907652905960459993088) (840329597358953928142849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (322792021018084285341356224268596212791788963440561748859747390528287669463621391994535223144084234019601358191201076492941025302936981408244919034390624257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (840329597358953928142849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (309953800122090325434421353789807546828515633463568404522216715544064985749557603154038395556618885751930381164880853099744560151106487708748906219159158784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (806907652905960459993088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (254803937578385770850782438020376837547132166677078891753961894221672194312991541362079385027077349951722424188616791872178744929977744566327592959 : Int) * 840329597358953928142849 * (309953800122090325434421353789807546828515633463568404522216715544064985749557603154038395556618885751930381164880853099744560151106487708748906219159158784 : Int) = (254803937578385770850782438020376837547132166677078891753961894221672194312991541362079385027077349951722424188616791872178744929977744566327592959 : Int) * 322792021018084285341356224268596212791788963440561748859747390528287669463621391994535223144084234019601358191201076492941025302936981408244919034390624257 * (806907652905960459993088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G037082P08LogY) * q11EdgeS001G037082P08LogP6) / ((1 : Rat) - (q11EdgeS001G037082P08LogY ^ 2))) = N3.frac (254803937578385770850782438020376837547132166677078891753961894221672194312991541362079385027077349951722424188616791872178744929977744566327592959) (309953800122090325434421353789807546828515633463568404522216715544064985749557603154038395556618885751930381164880853099744560151106487708748906219159158784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (309953800122090325434421353789807546828515633463568404522216715544064985749557603154038395556618885751930381164880853099744560151106487708748906219159158784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (154976900061045162717210676894903773414257816731784202261108357772032492874778801577019197778309442875965190582440426549872280075553243854374453109579579392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (254803937578385770850782438020376837547132166677078891753961894221672194312991541362079385027077349951722424188616791872178744929977744566327592959 : Int) * (154976900061045162717210676894903773414257816731784202261108357772032492874778801577019197778309442875965190582440426549872280075553243854374453109579579392 : Int) = (254803937578385770850782438020376837547132166677078891753961894221672194312991541362079385027077349951722424188616791872178744929977744566327592959 : Int) * 1 * 309953800122090325434421353789807546828515633463568404522216715544064985749557603154038395556618885751930381164880853099744560151106487708748906219159158784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G037082P08LogY) * q11EdgeS001G037082P08LogP6) / ((1 : Rat) - (q11EdgeS001G037082P08LogY ^ 2)))) = N3.frac (254803937578385770850782438020376837547132166677078891753961894221672194312991541362079385027077349951722424188616791872178744929977744566327592959) (154976900061045162717210676894903773414257816731784202261108357772032492874778801577019197778309442875965190582440426549872280075553243854374453109579579392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G037082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G037082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G037082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G037082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((733878235139 : Int) * 549755813888 - (366939117569 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G037082P08LogUp - q11EdgeS001G037082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733878235138 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (366939117569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (733878235138 : Int) = (1 : Int) * 1099511627776 * (366939117569 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G037082P08LogUp - q11EdgeS001G037082P08LogDown) / q11EdgeS001G037082P08LogDown) = N3.frac (1) (733878235138) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (147888314873761798855287524302867297797021547913525829751056255295611819920291272308424963101058041326111331122846769173755662523730305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (154976900061045162717210676894903773414257816731784202261108357772032492874778801577019197778309442875965190582440426549872280075553243854374453109579579392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-59788031004183846383835405094632156417375272668529451616112253074550373937059253589519486757145565344155110829631450908370504852970984 : Int) * 154976900061045162717210676894903773414257816731784202261108357772032492874778801577019197778309442875965190582440426549872280075553243854374453109579579392 - (254803937578385770850782438020376837547132166677078891753961894221672194312991541362079385027077349951722424188616791872178744929977744566327592959 : Int) * 147888314873761798855287524302867297797021547913525829751056255295611819920291272308424963101058041326111331122846769173755662523730305) * (59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920 : Int) = (-24121709982826906833948882779324444915872699910888899496002480886180903188723785445867073980409660332785538919924692536983265863951701679001799708910575568511 : Int) * 147888314873761798855287524302867297797021547913525829751056255295611819920291272308424963101058041326111331122846769173755662523730305 * 154976900061045162717210676894903773414257816731784202261108357772032492874778801577019197778309442875965190582440426549872280075553243854374453109579579392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P08LogY) * q11EdgeS001G037082P08LogP6) / ((1 : Rat) - (q11EdgeS001G037082P08LogY ^ 2))))) = N3.frac (-24121709982826906833948882779324444915872699910888899496002480886180903188723785445867073980409660332785538919924692536983265863951701679001799708910575568511) (59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G037082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (5690203335142363323795901356176181103180814689801875865032836698745013213805183277812232126679338026737842404769855901880343230160522354501167721480192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-24121709982826906833948882779324444915872699910888899496002480886180903188723785445867073980409660332785538919924692536983265863951701679001799708910575568511 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920) * (5690203335142363323795901356176181103180814689801875865032836698745013213805183277812232126679338026737842404769855901880343230160522354501167721480192000000000000000000000 : Int) = (1643722870724500023387956175196408801047039346358403047172669009440186268277872406144894730308942604280689362838631040582834215130775408172992478494644893929502947858208689 : Int) * 59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P08LogY) * q11EdgeS001G037082P08LogP6) / ((1 : Rat) - (q11EdgeS001G037082P08LogY ^ 2))))) + ((q11EdgeS001G037082P08LogK : Rat) * L2.lo)) = N3.frac (1643722870724500023387956175196408801047039346358403047172669009440186268277872406144894730308942604280689362838631040582834215130775408172992478494644893929502947858208689) (5690203335142363323795901356176181103180814689801875865032836698745013213805183277812232126679338026737842404769855901880343230160522354501167721480192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (147888314873761798855287524302867297797021547913525829751056255295611819920291272308424963101058041326111331122846769173755662523730305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (154976900061045162717210676894903773414257816731784202261108357772032492874778801577019197778309442875965190582440426549872280075553243854374453109579579392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-59788031004183846383835405094632156417375272668529451616112253074550373937059253589519486757145565344155110829631450908370504852970984 : Int) * 154976900061045162717210676894903773414257816731784202261108357772032492874778801577019197778309442875965190582440426549872280075553243854374453109579579392 + (254803937578385770850782438020376837547132166677078891753961894221672194312991541362079385027077349951722424188616791872178744929977744566327592959 : Int) * 147888314873761798855287524302867297797021547913525829751056255295611819920291272308424963101058041326111331122846769173755662523730305) * (59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920 : Int) = (-24121709786627874898591839224221967640182534999597131154651734235630244638036195824863587131608533861935979457098425911748336122374068082918936392838328990081 : Int) * 147888314873761798855287524302867297797021547913525829751056255295611819920291272308424963101058041326111331122846769173755662523730305 * 154976900061045162717210676894903773414257816731784202261108357772032492874778801577019197778309442875965190582440426549872280075553243854374453109579579392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P08LogY) * q11EdgeS001G037082P08LogP6) / ((1 : Rat) - (q11EdgeS001G037082P08LogY ^ 2))))) = N3.frac (-24121709786627874898591839224221967640182534999597131154651734235630244638036195824863587131608533861935979457098425911748336122374068082918936392838328990081) (59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733878235138 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-24121709786627874898591839224221967640182534999597131154651734235630244638036195824863587131608533861935979457098425911748336122374068082918936392838328990081 : Int) * 733878235138 + (1 : Int) * 59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920) * (59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920 : Int) = (-24121709786546572437683889490516036100527159608484670304156260254851742181978483238768394511914592659786980925195262438080796431875438769378554378899243514241 : Int) * 59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920 * 733878235138 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P08LogY) * q11EdgeS001G037082P08LogP6) / ((1 : Rat) - (q11EdgeS001G037082P08LogY ^ 2))))) + ((q11EdgeS001G037082P08LogUp - q11EdgeS001G037082P08LogDown) / q11EdgeS001G037082P08LogDown)) = N3.frac (-24121709786546572437683889490516036100527159608484670304156260254851742181978483238768394511914592659786980925195262438080796431875438769378554378899243514241) (59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G037082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (5690203335142363323795901356176181103180814689801875865032836698745013213805183277812232126679338026737842404769855901880343230160522354501167721480192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-24121709786546572437683889490516036100527159608484670304156260254851742181978483238768394511914592659786980925195262438080796431875438769378554378899243514241 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920) * (5690203335142363323795901356176181103180814689801875865032836698745013213805183277812232126679338026737842404769855901880343230160522354501167721480192000000000000000000000 : Int) = (1643722889443251396328464006324711489930979700992570446065139358825533436686822155599479994348159362208174865641868882609517643938081933770082833208124894726196193216407631 : Int) * 59666106523502387646126110604537952764489259441736917870526717742232509756789838607152391144649135507246598374239564221700827829087998883934164447188138065920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P08LogY) * q11EdgeS001G037082P08LogP6) / ((1 : Rat) - (q11EdgeS001G037082P08LogY ^ 2))))) + ((q11EdgeS001G037082P08LogUp - q11EdgeS001G037082P08LogDown) / q11EdgeS001G037082P08LogDown)) + ((q11EdgeS001G037082P08LogK : Rat) * L2.hi)) = N3.frac (1643722889443251396328464006324711489930979700992570446065139358825533436686822155599479994348159362208174865641868882609517643938081933770082833208124894726196193216407631) (5690203335142363323795901356176181103180814689801875865032836698745013213805183277812232126679338026737842404769855901880343230160522354501167721480192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (5690203335142363323795901356176181103180814689801875865032836698745013213805183277812232126679338026737842404769855901880343230160522354501167721480192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317614732331 : Int) * 5690203335142363323795901356176181103180814689801875865032836698745013213805183277812232126679338026737842404769855901880343230160522354501167721480192000000000000000000000 ≤ (1643722870724500023387956175196408801047039346358403047172669009440186268277872406144894730308942604280689362838631040582834215130775408172992478494644893929502947858208689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2729424292855072427176822584208014464111193998606306510517658819055160799677671641253174971407850438672359513546949004144003965327495345783340225027095190169488485896945664 rfl
  have hInt115 : (1643722870724500023387956175196408801047039346358403047172669009440186268277872406144894730308942604280689362838631040582834215130775408172992478494644893929502947858208689 : Int) * 1099511627776 < ((317614732331 : Int)+1) * 5690203335142363323795901356176181103180814689801875865032836698745013213805183277812232126679338026737842404769855901880343230160522354501167721480192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2960779042287290896619078771968166639069620691195569354515177879689852414127511636559057155271487588065482891222906897736339264833027008717827496453096809830511514103054335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P08LogY) * q11EdgeS001G037082P08LogP6) / ((1 : Rat) - (q11EdgeS001G037082P08LogY ^ 2))))) + ((q11EdgeS001G037082P08LogK : Rat) * L2.lo))) = N3.frac (317614732331) 1099511627776 := root129_rdn_cert (317614732331 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (5690203335142363323795901356176181103180814689801875865032836698745013213805183277812232126679338026737842404769855901880343230160522354501167721480192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317614735949 : Int)-1) * 5690203335142363323795901356176181103180814689801875865032836698745013213805183277812232126679338026737842404769855901880343230160522354501167721480192000000000000000000000 < (1643722889443251396328464006324711489930979700992570446065139358825533436686822155599479994348159362208174865641868882609517643938081933770082833208124894726196193216407631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2748753078979535269357029453779924327812562727953276129245825678539109535728167645151546981189145085726232191018391537509148676161965355427321396766598232106963391957958655 rfl
  have hInt119 : (1643722889443251396328464006324711489930979700992570446065139358825533436686822155599479994348159362208174865641868882609517643938081933770082833208124894726196193216407631 : Int) * 1099511627776 ≤ (317614735949 : Int) * 5690203335142363323795901356176181103180814689801875865032836698745013213805183277812232126679338026737842404769855901880343230160522354501167721480192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2941450256162828054438871902396256775368251961848599735787011020205903678077015632660685145490192941011610213751464364371194553998556999073846324713593767893036608042041344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P08LogY) * q11EdgeS001G037082P08LogP6) / ((1 : Rat) - (q11EdgeS001G037082P08LogY ^ 2))))) + ((q11EdgeS001G037082P08LogUp - q11EdgeS001G037082P08LogDown) / q11EdgeS001G037082P08LogDown)) + ((q11EdgeS001G037082P08LogK : Rat) * L2.hi))) = N3.frac (317614735949) 1099511627776 := root129_rup_cert (317614735949 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G037082P08LogPositive.lo = N3.frac (317614732331) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G037082P08LogPositive.hi = N3.frac (317614735949) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317614732331 : Int) * 1099511627776 = (317614732331 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P08LogY) * q11EdgeS001G037082P08LogP6) / ((1 : Rat) - (q11EdgeS001G037082P08LogY ^ 2))))) + ((q11EdgeS001G037082P08LogK : Rat) * L2.lo))) = q11EdgeS001G037082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317614735949 : Int) * 1099511627776 = (317614735949 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G037082P08LogY * q11EdgeS001G037082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P08LogY) * q11EdgeS001G037082P08LogP6) / ((1 : Rat) - (q11EdgeS001G037082P08LogY ^ 2))))) + ((q11EdgeS001G037082P08LogUp - q11EdgeS001G037082P08LogDown) / q11EdgeS001G037082P08LogDown)) + ((q11EdgeS001G037082P08LogK : Rat) * L2.hi))) = q11EdgeS001G037082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G037082P08LogValue : QI := ⟨((317614732331 : Rat) / 1099511627776), ((317614735949 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082P08LogValue_exact : logI q11EdgeS001G037082P08LogArgument = q11EdgeS001G037082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082P08LogArgument q11EdgeS001G037082P08LogK q11EdgeS001G037082P08LogPositive q11EdgeS001G037082P08LogValue q11EdgeS001G037082P08LogK_exact q11EdgeS001G037082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P08LogArgument = N3.frac (8205500031628972371863921879144529149521) (6146825361834258508822600571388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt7 : (0 : Int) * 6146825361834258508822600571388025000000 < (8205500031628972371863921879144529149521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8205500031628972371863921879144529149520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P08LogPositive.lo = N3.frac (317614732331) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G037082P08LogPositive.hi = N3.frac (317614735949) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G037082P08LogValue.lo = N3.frac (317614732331) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G037082P08LogValue.hi = N3.frac (317614735949) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317614732331 : Int) * 1099511627776 = (317614732331 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G037082P08LogPositive.lo = q11EdgeS001G037082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317614735949 : Int) * 1099511627776 = (317614735949 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G037082P08LogPositive.hi = q11EdgeS001G037082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082P08AtanMagnitude : Rat := ((89956325385011902711 : Rat) / 10647044418750000000)
def q11EdgeS001G037082P08AtanReduced : Rat := ((10647044418750000000 : Rat) / 89956325385011902711)
def q11EdgeS001G037082P08AtanRatio : Rat := ((10647044418750000000 : Rat) / 89956325385011902711)
def q11EdgeS001G037082P08AtanDown : Rat := ((130135919733 : Rat) / 1099511627776)
def q11EdgeS001G037082P08AtanUp : Rat := ((65067959867 : Rat) / 549755813888)
def q11EdgeS001G037082P08AtanIndex : Nat := 0
theorem q11EdgeS001G037082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082P08AtanArgument = q11EdgeS001G037082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082P08AtanArgument = N3.frac (89956325385011902711) (10647044418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (0 : Int) * 10647044418750000000 ≤ (89956325385011902711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89956325385011902711 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082P08AtanMagnitude = N3.frac (89956325385011902711) (10647044418750000000) := rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89956325385011902711 : Int) * 10647044418750000000 = (89956325385011902711 : Int) * 10647044418750000000 := rfl
  have hBridge11 : q11EdgeS001G037082P08AtanArgument = q11EdgeS001G037082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082P08AtanMagnitude = q11EdgeS001G037082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G037082P08AtanMagnitude = N3.frac (89956325385011902711) (10647044418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (1 : Int) * 10647044418750000000 < (89956325385011902711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79309280966261902710 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (89956325385011902711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (89956325385011902711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10647044418750000000 * (89956325385011902711 : Int) = (10647044418750000000 : Int) * 1 * (89956325385011902711 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082P08AtanMagnitude) = N3.frac (10647044418750000000) (89956325385011902711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082P08AtanReduced = N3.frac (10647044418750000000) (89956325385011902711) := rfl
  have hInt14 : (89956325385011902711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (89956325385011902711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10647044418750000000 : Int) * 89956325385011902711 = (10647044418750000000 : Int) * 89956325385011902711 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082P08AtanMagnitude) = q11EdgeS001G037082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082P08AtanIndex_exact : atIdx q11EdgeS001G037082P08AtanReduced = q11EdgeS001G037082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G037082P08AtanReduced = N3.frac (10647044418750000000) (89956325385011902711) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (89956325385011902711 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 89956325385011902710 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10647044418750000000 : Int) * 8 < (1 : Int) * 89956325385011902711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4779970035011902710 rfl
  have hBridge13 : q11EdgeS001G037082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082P08AtanIndex]
theorem q11EdgeS001G037082P08AtanRatio_exact : (q11EdgeS001G037082P08AtanReduced - (q11EdgeS001G037082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082P08AtanReduced * ((q11EdgeS001G037082P08AtanIndex : Rat) / 4)) = q11EdgeS001G037082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G037082P08AtanReduced = N3.frac (10647044418750000000) (89956325385011902711) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (89956325385011902711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89956325385011902711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10647044418750000000 : Int) * 1 - (0 : Int) * 89956325385011902711) * (89956325385011902711 : Int) = (10647044418750000000 : Int) * 89956325385011902711 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082P08AtanReduced - ((q11EdgeS001G037082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (10647044418750000000) (89956325385011902711) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (89956325385011902711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10647044418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 89956325385011902711 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082P08AtanReduced * ((q11EdgeS001G037082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082P08AtanReduced * ((q11EdgeS001G037082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (89956325385011902711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (89956325385011902711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10647044418750000000 : Int) * 1 * (89956325385011902711 : Int) = (10647044418750000000 : Int) * 89956325385011902711 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P08AtanReduced - ((q11EdgeS001G037082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P08AtanReduced * ((q11EdgeS001G037082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10647044418750000000) (89956325385011902711) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082P08AtanRatio = N3.frac (10647044418750000000) (89956325385011902711) := rfl
  have hInt35 : (89956325385011902711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (89956325385011902711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10647044418750000000 : Int) * 89956325385011902711 = (10647044418750000000 : Int) * 89956325385011902711 := rfl
  have hBridge38 : ((q11EdgeS001G037082P08AtanReduced - ((q11EdgeS001G037082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P08AtanReduced * ((q11EdgeS001G037082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082P08AtanDown_exact : rdn q11EdgeS001G037082P08AtanRatio = q11EdgeS001G037082P08AtanDown := by
  have hBridge1 : q11EdgeS001G037082P08AtanRatio = N3.frac (10647044418750000000) (89956325385011902711) := rfl
  have hInt2 : 0 < (89956325385011902711 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (130135919733 : Int) * 89956325385011902711 ≤ (10647044418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83648982751698903837 rfl
  have hInt4 : (10647044418750000000 : Int) * 1099511627776 < ((130135919733 : Int)+1) * 89956325385011902711 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6307342633312998873 rfl
  have hBridge5 : (rdn q11EdgeS001G037082P08AtanRatio) = N3.frac (130135919733) 1099511627776 := root129_rdn_cert (130135919733 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130135919733 : Int) * 1099511627776 = (130135919733 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082P08AtanRatio) = q11EdgeS001G037082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082P08AtanUp_exact : rup q11EdgeS001G037082P08AtanRatio = q11EdgeS001G037082P08AtanUp := by
  have hBridge1 : q11EdgeS001G037082P08AtanRatio = N3.frac (10647044418750000000) (89956325385011902711) := rfl
  have hInt2 : 0 < (89956325385011902711 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((130135919734 : Int)-1) * 89956325385011902711 < (10647044418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83648982751698903836 rfl
  have hInt4 : (10647044418750000000 : Int) * 1099511627776 ≤ (130135919734 : Int) * 89956325385011902711 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6307342633312998874 rfl
  have hBridge5 : (rup q11EdgeS001G037082P08AtanRatio) = N3.frac (130135919734) 1099511627776 := root129_rup_cert (130135919734 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P08AtanUp = N3.frac (65067959867) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (130135919734 : Int) * 549755813888 = (65067959867 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082P08AtanRatio) = q11EdgeS001G037082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082P08AtanH0 : Rat := ((989562543992082185813034712475989939060506095231846885303146683228026603739290239094632856142289700768516203636516136808277 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G037082P08AtanH1 : Rat := ((815511401439558039731544138192979537451385251933496040498509120522704651435944657192916559566794441 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G037082P08AtanH2 : Rat := ((134700578314947333803094932896948113934157844124433023050831980392590310757 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G037082P08AtanH3 : Rat := ((15903362709155324270939965978131083733221039035991 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G037082P08AtanH4 : Rat := ((13145765797318136552646335 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G037082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P08AtanP1 : Rat := ((16935357604753818791289 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G037082P08AtanP2 : Rat := ((286806337200893002414756752993212408942281521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G037082P08AtanP3 : Rat := ((4857167883806731390477943657265659623966118664706142315126180470569 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G037082P08AtanP4 : Rat := ((82257875058592341343375076563209536332544631987202923510095851516089445860519600818073441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G037082P08AtanP5 : Rat := ((1393066529924421285456360336704088310497320450878495585795970783658207901276488709319991359643968260880253055449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G037082P08AtanP6 : Rat := ((23592079851483561289725615440291119450839825831693642931744756244275310810999252763646573500814428175483789163838687565623014275183761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G037082P08AtanH6_exact : hsum (-q11EdgeS001G037082P08AtanDown ^ 2) 6 0 = q11EdgeS001G037082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130135919733 : Int) * (130135919733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16935357604753818791289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08AtanDown ^ 2) = (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) := pow_two q11EdgeS001G037082P08AtanDown
  have hBridge8 : (q11EdgeS001G037082P08AtanDown ^ 2) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P08AtanDown ^ 2)) = N3.frac (-16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082P08AtanH5_exact : hsum (-q11EdgeS001G037082P08AtanDown ^ 2) 5 1 = q11EdgeS001G037082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130135919733 : Int) * (130135919733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16935357604753818791289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08AtanDown ^ 2) = (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) := pow_two q11EdgeS001G037082P08AtanDown
  have hBridge8 : (q11EdgeS001G037082P08AtanDown ^ 2) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P08AtanDown ^ 2)) = N3.frac (-16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16935357604753818791289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH6)) = q11EdgeS001G037082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P08AtanDown ^ 2) 5 0 q11EdgeS001G037082P08AtanH6 q11EdgeS001G037082P08AtanH5 q11EdgeS001G037082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d95be9da9d02c44c : q11EdgeS001G037082P08AtanH4 = N3.frac (13145765797318136552646335) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P08AtanH4_exact : hsum (-q11EdgeS001G037082P08AtanDown ^ 2) 4 2 = q11EdgeS001G037082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130135919733 : Int) * (130135919733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16935357604753818791289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08AtanDown ^ 2) = (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) := pow_two q11EdgeS001G037082P08AtanDown
  have hBridge8 : (q11EdgeS001G037082P08AtanDown ^ 2) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P08AtanDown ^ 2)) = N3.frac (-16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P08AtanH4 = N3.frac (13145765797318136552646335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d95be9da9d02c44c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16935357604753818791289 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16935357604753818791289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH5) = N3.frac (-16935357604753818791289) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16935357604753818791289 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13145765797318136552646335 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH5)) = N3.frac (13145765797318136552646335) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13145765797318136552646335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13145765797318136552646335 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH5)) = q11EdgeS001G037082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P08AtanDown ^ 2) 4 1 q11EdgeS001G037082P08AtanH5 q11EdgeS001G037082P08AtanH4 q11EdgeS001G037082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dfb1a9de26e00688 : q11EdgeS001G037082P08AtanH3 = N3.frac (15903362709155324270939965978131083733221039035991) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P08AtanH3_exact : hsum (-q11EdgeS001G037082P08AtanDown ^ 2) 3 3 = q11EdgeS001G037082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130135919733 : Int) * (130135919733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16935357604753818791289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08AtanDown ^ 2) = (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) := pow_two q11EdgeS001G037082P08AtanDown
  have hBridge8 : (q11EdgeS001G037082P08AtanDown ^ 2) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P08AtanDown ^ 2)) = N3.frac (-16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P08AtanH3 = N3.frac (15903362709155324270939965978131083733221039035991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfb1a9de26e00688
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P08AtanH4 = N3.frac (13145765797318136552646335) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d95be9da9d02c44c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16935357604753818791289 : Int) * (13145765797318136552646335 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-24736471640658261328652454535432783284888419535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH4) = N3.frac (-24736471640658261328652454535432783284888419535) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-24736471640658261328652454535432783284888419535 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15903362709155324270939965978131083733221039035991 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH4)) = N3.frac (15903362709155324270939965978131083733221039035991) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15903362709155324270939965978131083733221039035991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15903362709155324270939965978131083733221039035991 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH4)) = q11EdgeS001G037082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P08AtanDown ^ 2) 3 2 q11EdgeS001G037082P08AtanH4 q11EdgeS001G037082P08AtanH3 q11EdgeS001G037082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f4b547910625d57d : q11EdgeS001G037082P08AtanH2 = N3.frac (134700578314947333803094932896948113934157844124433023050831980392590310757) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P08AtanH2_exact : hsum (-q11EdgeS001G037082P08AtanDown ^ 2) 2 4 = q11EdgeS001G037082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130135919733 : Int) * (130135919733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16935357604753818791289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08AtanDown ^ 2) = (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) := pow_two q11EdgeS001G037082P08AtanDown
  have hBridge8 : (q11EdgeS001G037082P08AtanDown ^ 2) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P08AtanDown ^ 2)) = N3.frac (-16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P08AtanH2 = N3.frac (134700578314947333803094932896948113934157844124433023050831980392590310757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4b547910625d57d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P08AtanH3 = N3.frac (15903362709155324270939965978131083733221039035991) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_dfb1a9de26e00688
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-16935357604753818791289 : Int) * (15903362709155324270939965978131083733221039035991 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-269329134597651914963794932051322356911683186997927344906339421388282399 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH3) = N3.frac (-269329134597651914963794932051322356911683186997927344906339421388282399) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-269329134597651914963794932051322356911683186997927344906339421388282399 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134700578314947333803094932896948113934157844124433023050831980392590310757 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH3)) = N3.frac (134700578314947333803094932896948113934157844124433023050831980392590310757) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134700578314947333803094932896948113934157844124433023050831980392590310757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134700578314947333803094932896948113934157844124433023050831980392590310757 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH3)) = q11EdgeS001G037082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P08AtanDown ^ 2) 2 3 q11EdgeS001G037082P08AtanH3 q11EdgeS001G037082P08AtanH2 q11EdgeS001G037082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e0e4fac653fdc979 : q11EdgeS001G037082P08AtanH1 = N3.frac (815511401439558039731544138192979537451385251933496040498509120522704651435944657192916559566794441) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P08AtanH1_exact : hsum (-q11EdgeS001G037082P08AtanDown ^ 2) 1 5 = q11EdgeS001G037082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130135919733 : Int) * (130135919733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16935357604753818791289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08AtanDown ^ 2) = (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) := pow_two q11EdgeS001G037082P08AtanDown
  have hBridge8 : (q11EdgeS001G037082P08AtanDown ^ 2) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P08AtanDown ^ 2)) = N3.frac (-16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P08AtanH1 = N3.frac (815511401439558039731544138192979537451385251933496040498509120522704651435944657192916559566794441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0e4fac653fdc979
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P08AtanH2 = N3.frac (134700578314947333803094932896948113934157844124433023050831980392590310757) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f4b547910625d57d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-16935357604753818791289 : Int) * (134700578314947333803094932896948113934157844124433023050831980392590310757 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-2281202463330780663513072894099342223551996391271758643700632829616647663200651521974614634595773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH2) = N3.frac (-2281202463330780663513072894099342223551996391271758643700632829616647663200651521974614634595773) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-2281202463330780663513072894099342223551996391271758643700632829616647663200651521974614634595773 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (815511401439558039731544138192979537451385251933496040498509120522704651435944657192916559566794441 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH2)) = N3.frac (815511401439558039731544138192979537451385251933496040498509120522704651435944657192916559566794441) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (815511401439558039731544138192979537451385251933496040498509120522704651435944657192916559566794441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (815511401439558039731544138192979537451385251933496040498509120522704651435944657192916559566794441 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH2)) = q11EdgeS001G037082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P08AtanDown ^ 2) 1 4 q11EdgeS001G037082P08AtanH2 q11EdgeS001G037082P08AtanH1 q11EdgeS001G037082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f6e8f9441bce02a : q11EdgeS001G037082P08AtanH0 = N3.frac (989562543992082185813034712475989939060506095231846885303146683228026603739290239094632856142289700768516203636516136808277) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P08AtanH0_exact : hsum (-q11EdgeS001G037082P08AtanDown ^ 2) 0 6 = q11EdgeS001G037082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (130135919733 : Int) * (130135919733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16935357604753818791289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P08AtanDown ^ 2) = (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) := pow_two q11EdgeS001G037082P08AtanDown
  have hBridge8 : (q11EdgeS001G037082P08AtanDown ^ 2) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P08AtanDown ^ 2)) = N3.frac (-16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P08AtanH0 = N3.frac (989562543992082185813034712475989939060506095231846885303146683228026603739290239094632856142289700768516203636516136808277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f6e8f9441bce02a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P08AtanH1 = N3.frac (815511401439558039731544138192979537451385251933496040498509120522704651435944657192916559566794441) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e0e4fac653fdc979
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-16935357604753818791289 : Int) * (815511401439558039731544138192979537451385251933496040498509120522704651435944657192916559566794441 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-4603659071377621204494168745169632556430635007404167136657169040122730737193620837780604870563364334306517572991648141483 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH1) = N3.frac (-4603659071377621204494168745169632556430635007404167136657169040122730737193620837780604870563364334306517572991648141483) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-4603659071377621204494168745169632556430635007404167136657169040122730737193620837780604870563364334306517572991648141483 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (989562543992082185813034712475989939060506095231846885303146683228026603739290239094632856142289700768516203636516136808277 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH1)) = N3.frac (989562543992082185813034712475989939060506095231846885303146683228026603739290239094632856142289700768516203636516136808277) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (989562543992082185813034712475989939060506095231846885303146683228026603739290239094632856142289700768516203636516136808277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (989562543992082185813034712475989939060506095231846885303146683228026603739290239094632856142289700768516203636516136808277 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P08AtanDown ^ 2)) * q11EdgeS001G037082P08AtanH1)) = q11EdgeS001G037082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P08AtanDown ^ 2) 0 5 q11EdgeS001G037082P08AtanH1 q11EdgeS001G037082P08AtanH0 q11EdgeS001G037082P08AtanH1_exact hBridge33
theorem q11EdgeS001G037082P08AtanP0_exact : (q11EdgeS001G037082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G037082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a83226155fb73890 : q11EdgeS001G037082P08AtanP1 = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P08AtanP1_exact : (q11EdgeS001G037082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G037082P08AtanP1 = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a83226155fb73890
  have hBridge2 : q11EdgeS001G037082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130135919733 : Int) * (130135919733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16935357604753818791289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P08AtanDown ^ 2) = (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) := pow_two q11EdgeS001G037082P08AtanDown
  have hBridge10 : (q11EdgeS001G037082P08AtanDown ^ 2) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16935357604753818791289 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16935357604753818791289 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P08AtanP0 * (q11EdgeS001G037082P08AtanDown ^ 2)) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16935357604753818791289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16935357604753818791289 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P08AtanP0 * (q11EdgeS001G037082P08AtanDown ^ 2)) = q11EdgeS001G037082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P08AtanDown ^ 2) 0 q11EdgeS001G037082P08AtanP0 q11EdgeS001G037082P08AtanP1 q11EdgeS001G037082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c17ef43233b752f7 : q11EdgeS001G037082P08AtanP2 = N3.frac (286806337200893002414756752993212408942281521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P08AtanP2_exact : (q11EdgeS001G037082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G037082P08AtanP2 = N3.frac (286806337200893002414756752993212408942281521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c17ef43233b752f7
  have hBridge2 : q11EdgeS001G037082P08AtanP1 = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a83226155fb73890
  have hBridge3 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130135919733 : Int) * (130135919733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16935357604753818791289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P08AtanDown ^ 2) = (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) := pow_two q11EdgeS001G037082P08AtanDown
  have hBridge10 : (q11EdgeS001G037082P08AtanDown ^ 2) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16935357604753818791289 : Int) * (16935357604753818791289 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (286806337200893002414756752993212408942281521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P08AtanP1 * (q11EdgeS001G037082P08AtanDown ^ 2)) = N3.frac (286806337200893002414756752993212408942281521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (286806337200893002414756752993212408942281521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (286806337200893002414756752993212408942281521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P08AtanP1 * (q11EdgeS001G037082P08AtanDown ^ 2)) = q11EdgeS001G037082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P08AtanDown ^ 2) 1 q11EdgeS001G037082P08AtanP1 q11EdgeS001G037082P08AtanP2 q11EdgeS001G037082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3d4ddeea9e4e3394 : q11EdgeS001G037082P08AtanP3 = N3.frac (4857167883806731390477943657265659623966118664706142315126180470569) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P08AtanP3_exact : (q11EdgeS001G037082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G037082P08AtanP3 = N3.frac (4857167883806731390477943657265659623966118664706142315126180470569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d4ddeea9e4e3394
  have hBridge2 : q11EdgeS001G037082P08AtanP2 = N3.frac (286806337200893002414756752993212408942281521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c17ef43233b752f7
  have hBridge3 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130135919733 : Int) * (130135919733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16935357604753818791289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P08AtanDown ^ 2) = (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) := pow_two q11EdgeS001G037082P08AtanDown
  have hBridge10 : (q11EdgeS001G037082P08AtanDown ^ 2) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (286806337200893002414756752993212408942281521 : Int) * (16935357604753818791289 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4857167883806731390477943657265659623966118664706142315126180470569 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P08AtanP2 * (q11EdgeS001G037082P08AtanDown ^ 2)) = N3.frac (4857167883806731390477943657265659623966118664706142315126180470569) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4857167883806731390477943657265659623966118664706142315126180470569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4857167883806731390477943657265659623966118664706142315126180470569 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P08AtanP2 * (q11EdgeS001G037082P08AtanDown ^ 2)) = q11EdgeS001G037082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P08AtanDown ^ 2) 2 q11EdgeS001G037082P08AtanP2 q11EdgeS001G037082P08AtanP3 q11EdgeS001G037082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_087d43cab1f6e3fb : q11EdgeS001G037082P08AtanP4 = N3.frac (82257875058592341343375076563209536332544631987202923510095851516089445860519600818073441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P08AtanP4_exact : (q11EdgeS001G037082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G037082P08AtanP4 = N3.frac (82257875058592341343375076563209536332544631987202923510095851516089445860519600818073441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_087d43cab1f6e3fb
  have hBridge2 : q11EdgeS001G037082P08AtanP3 = N3.frac (4857167883806731390477943657265659623966118664706142315126180470569) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d4ddeea9e4e3394
  have hBridge3 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130135919733 : Int) * (130135919733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16935357604753818791289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P08AtanDown ^ 2) = (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) := pow_two q11EdgeS001G037082P08AtanDown
  have hBridge10 : (q11EdgeS001G037082P08AtanDown ^ 2) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4857167883806731390477943657265659623966118664706142315126180470569 : Int) * (16935357604753818791289 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (82257875058592341343375076563209536332544631987202923510095851516089445860519600818073441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P08AtanP3 * (q11EdgeS001G037082P08AtanDown ^ 2)) = N3.frac (82257875058592341343375076563209536332544631987202923510095851516089445860519600818073441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (82257875058592341343375076563209536332544631987202923510095851516089445860519600818073441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (82257875058592341343375076563209536332544631987202923510095851516089445860519600818073441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P08AtanP3 * (q11EdgeS001G037082P08AtanDown ^ 2)) = q11EdgeS001G037082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P08AtanDown ^ 2) 3 q11EdgeS001G037082P08AtanP3 q11EdgeS001G037082P08AtanP4 q11EdgeS001G037082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dfca76d7abe9688c : q11EdgeS001G037082P08AtanP5 = N3.frac (1393066529924421285456360336704088310497320450878495585795970783658207901276488709319991359643968260880253055449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P08AtanP5_exact : (q11EdgeS001G037082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G037082P08AtanP5 = N3.frac (1393066529924421285456360336704088310497320450878495585795970783658207901276488709319991359643968260880253055449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dfca76d7abe9688c
  have hBridge2 : q11EdgeS001G037082P08AtanP4 = N3.frac (82257875058592341343375076563209536332544631987202923510095851516089445860519600818073441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_087d43cab1f6e3fb
  have hBridge3 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130135919733 : Int) * (130135919733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16935357604753818791289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P08AtanDown ^ 2) = (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) := pow_two q11EdgeS001G037082P08AtanDown
  have hBridge10 : (q11EdgeS001G037082P08AtanDown ^ 2) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (82257875058592341343375076563209536332544631987202923510095851516089445860519600818073441 : Int) * (16935357604753818791289 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1393066529924421285456360336704088310497320450878495585795970783658207901276488709319991359643968260880253055449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P08AtanP4 * (q11EdgeS001G037082P08AtanDown ^ 2)) = N3.frac (1393066529924421285456360336704088310497320450878495585795970783658207901276488709319991359643968260880253055449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1393066529924421285456360336704088310497320450878495585795970783658207901276488709319991359643968260880253055449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1393066529924421285456360336704088310497320450878495585795970783658207901276488709319991359643968260880253055449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P08AtanP4 * (q11EdgeS001G037082P08AtanDown ^ 2)) = q11EdgeS001G037082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P08AtanDown ^ 2) 4 q11EdgeS001G037082P08AtanP4 q11EdgeS001G037082P08AtanP5 q11EdgeS001G037082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_15bc66e30ea5c254 : q11EdgeS001G037082P08AtanP6 = N3.frac (23592079851483561289725615440291119450839825831693642931744756244275310810999252763646573500814428175483789163838687565623014275183761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P08AtanP6_exact : (q11EdgeS001G037082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G037082P08AtanP6 = N3.frac (23592079851483561289725615440291119450839825831693642931744756244275310810999252763646573500814428175483789163838687565623014275183761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_15bc66e30ea5c254
  have hBridge2 : q11EdgeS001G037082P08AtanP5 = N3.frac (1393066529924421285456360336704088310497320450878495585795970783658207901276488709319991359643968260880253055449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_dfca76d7abe9688c
  have hBridge3 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (130135919733 : Int) * (130135919733 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16935357604753818791289 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P08AtanDown ^ 2) = (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanDown) := pow_two q11EdgeS001G037082P08AtanDown
  have hBridge10 : (q11EdgeS001G037082P08AtanDown ^ 2) = N3.frac (16935357604753818791289) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1393066529924421285456360336704088310497320450878495585795970783658207901276488709319991359643968260880253055449 : Int) * (16935357604753818791289 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (23592079851483561289725615440291119450839825831693642931744756244275310810999252763646573500814428175483789163838687565623014275183761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P08AtanP5 * (q11EdgeS001G037082P08AtanDown ^ 2)) = N3.frac (23592079851483561289725615440291119450839825831693642931744756244275310810999252763646573500814428175483789163838687565623014275183761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23592079851483561289725615440291119450839825831693642931744756244275310810999252763646573500814428175483789163838687565623014275183761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (23592079851483561289725615440291119450839825831693642931744756244275310810999252763646573500814428175483789163838687565623014275183761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P08AtanP5 * (q11EdgeS001G037082P08AtanDown ^ 2)) = q11EdgeS001G037082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P08AtanDown ^ 2) 5 q11EdgeS001G037082P08AtanP5 q11EdgeS001G037082P08AtanP6 q11EdgeS001G037082P08AtanP5_exact hBridge19
def q11EdgeS001G037082P08AtanSeries : QI := ⟨((2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803 : Rat) / (5005 * 2 ^ 520)), ((2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G037082P08AtanShifted : QI := ⟨((2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803 : Rat) / (5005 * 2 ^ 520)), ((2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G037082P08AtanPositive : QI := ⟨((476094847036293245087247203268033202639352730598426652659126871164072382193855520128684276679195490396905535458176821749358233730802282849672473659138931804330087093629937423 : Rat) / (95462799072265625 * 2 ^ 520)), ((476094847036636346357500202748014340135408243580824365660908414655317315346685351817087625257594546409217810537341605875043323325641409575946410953263566543492433600301701361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G037082P08AtanValue : QI := ⟨((1597575523397 : Rat) / 1099511627776), ((1597575523399 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_eb68ad376d9fe8bc : q11EdgeS001G037082P08AtanSeries.lo = N3.frac (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e59d9b032d027bc9 : q11EdgeS001G037082P08AtanSeries.hi = N3.frac (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P08AtanSeries_exact : atser q11EdgeS001G037082P08AtanRatio = q11EdgeS001G037082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082P08AtanRatio q11EdgeS001G037082P08AtanDown q11EdgeS001G037082P08AtanUp q11EdgeS001G037082P08AtanH0 q11EdgeS001G037082P08AtanP6 q11EdgeS001G037082P08AtanSeries
    q11EdgeS001G037082P08AtanDown_exact q11EdgeS001G037082P08AtanUp_exact q11EdgeS001G037082P08AtanH0_exact q11EdgeS001G037082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P08AtanDown = N3.frac (130135919733) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082P08AtanUp = N3.frac (65067959867) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G037082P08AtanH0 = N3.frac (989562543992082185813034712475989939060506095231846885303146683228026603739290239094632856142289700768516203636516136808277) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f6e8f9441bce02a
  have hBridge7 : q11EdgeS001G037082P08AtanP6 = N3.frac (23592079851483561289725615440291119450839825831693642931744756244275310810999252763646573500814428175483789163838687565623014275183761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_15bc66e30ea5c254
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (130135919733 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130135919733 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (130135919733 : Int) * (989562543992082185813034712475989939060506095231846885303146683228026603739290239094632856142289700768516203636516136808277 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (128777631795736888720504276687918160399293582639448880291156354140887647440204872213209519958037548526044213089951546687441182482030041 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanH0) = N3.frac (128777631795736888720504276687918160399293582639448880291156354140887647440204872213209519958037548526044213089951546687441182482030041) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (130135919733 : Int) * (23592079851483561289725615440291119450839825831693642931744756244275310810999252763646573500814428175483789163838687565623014275183761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3070177009887191292968718648531750575007206613872983884011898396248662388453825891172888909482471235173052025068006631199981755852827095321055813 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanP6) = N3.frac (3070177009887191292968718648531750575007206613872983884011898396248662388453825891172888909482471235173052025068006631199981755852827095321055813) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3070177009887191292968718648531750575007206613872983884011898396248662388453825891172888909482471235173052025068006631199981755852827095321055813 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3070177009887191292968718648531750575007206613872983884011898396248662388453825891172888909482471235173052025068006631199981755852827095321055813 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanP6) / (13 : Rat)) = N3.frac (3070177009887191292968718648531750575007206613872983884011898396248662388453825891172888909482471235173052025068006631199981755852827095321055813) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((128777631795736888720504276687918160399293582639448880291156354140887647440204872213209519958037548526044213089951546687441182482030041 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3070177009887191292968718648531750575007206613872983884011898396248662388453825891172888909482471235173052025068006631199981755852827095321055813 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanH0) - ((q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanP6) / (13 : Rat))) = N3.frac (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((128777631795736888720504276687918160399293582639448880291156354140887647440204872213209519958037548526044213089951546687441182482030041 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3070177009887191292968718648531750575007206613872983884011898396248662388453825891172888909482471235173052025068006631199981755852827095321055813 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2023873852868179948079108456996862656185940918753696781987507850917549813481171298597468857041267873780101440251933898881762739482370491005705024936498949519813 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanH0) + ((q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanP6) / (13 : Rat))) = N3.frac (2023873852868179948079108456996862656185940918753696781987507850917549813481171298597468857041267873780101440251933898881762739482370491005705024936498949519813) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65067959867 : Int) * 1099511627776 - (130135919733 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G037082P08AtanUp - q11EdgeS001G037082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((2023873852868179948079108456996862656185940918753696781987507850917549813481171298597468857041267873780101440251933898881762739482370491005705024936498949519813 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanH0) + ((q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P08AtanUp - q11EdgeS001G037082P08AtanDown)) = N3.frac (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082P08AtanSeries.lo = N3.frac (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb68ad376d9fe8bc
  have hBridge52 : q11EdgeS001G037082P08AtanSeries.hi = N3.frac (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e59d9b032d027bc9
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanH0) - ((q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanP6) / (13 : Rat))) = q11EdgeS001G037082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanH0) + ((q11EdgeS001G037082P08AtanDown * q11EdgeS001G037082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P08AtanUp - q11EdgeS001G037082P08AtanDown)) = q11EdgeS001G037082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a7e421e292f5732b : q11EdgeS001G037082P08AtanShifted.lo = N3.frac (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ba3fe4dcef13ca88 : q11EdgeS001G037082P08AtanShifted.hi = N3.frac (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P08AtanShifted_exact : atanS q11EdgeS001G037082P08AtanReduced = q11EdgeS001G037082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082P08AtanReduced q11EdgeS001G037082P08AtanRatio q11EdgeS001G037082P08AtanIndex q11EdgeS001G037082P08AtanSeries q11EdgeS001G037082P08AtanShifted
    q11EdgeS001G037082P08AtanIndex_exact q11EdgeS001G037082P08AtanRatio_exact q11EdgeS001G037082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P08AtanSeries.lo = N3.frac (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eb68ad376d9fe8bc
  have hBridge5 : q11EdgeS001G037082P08AtanSeries.hi = N3.frac (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e59d9b032d027bc9
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082P08AtanSeries.lo) = N3.frac (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082P08AtanSeries.hi) = N3.frac (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082P08AtanShifted.lo = N3.frac (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7e421e292f5732b
  have hBridge17 : q11EdgeS001G037082P08AtanShifted.hi = N3.frac (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba3fe4dcef13ca88
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082P08AtanSeries.lo) = q11EdgeS001G037082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082P08AtanSeries.hi) = q11EdgeS001G037082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_d6a756effdce904e : q11EdgeS001G037082P08AtanPositive.lo = N3.frac (476094847036293245087247203268033202639352730598426652659126871164072382193855520128684276679195490396905535458176821749358233730802282849672473659138931804330087093629937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e8ecafbd4c635ac : q11EdgeS001G037082P08AtanPositive.hi = N3.frac (476094847036636346357500202748014340135408243580824365660908414655317315346685351817087625257594546409217810537341605875043323325641409575946410953263566543492433600301701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P08AtanPositive_exact : atanP q11EdgeS001G037082P08AtanMagnitude = q11EdgeS001G037082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082P08AtanMagnitude q11EdgeS001G037082P08AtanReduced q11EdgeS001G037082P08AtanShifted q11EdgeS001G037082P08AtanPositive
    q11EdgeS001G037082P08AtanReduced_exact q11EdgeS001G037082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P08AtanMagnitude = N3.frac (89956325385011902711) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (1 : Int) * 10647044418750000000 < (89956325385011902711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79309280966261902710 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082P08AtanShifted.lo = N3.frac (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a7e421e292f5732b
  have hBridge24 : q11EdgeS001G037082P08AtanShifted.hi = N3.frac (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ba3fe4dcef13ca88
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (2023873852883804299573439998114927550321055716113968515691546031527599894064096284150261783969970005825934217567588832672025379629962208123979862804456931850693 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (476094847036293245087247203268033202639352730598426652659126871164072382193855520128684276679195490396905535458176821749358233730802282849672473659138931804330087093629937423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P08AtanShifted.hi) = N3.frac (476094847036293245087247203268033202639352730598426652659126871164072382193855520128684276679195490396905535458176821749358233730802282849672473659138931804330087093629937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (2023873852865815911781495319701276742826571470810941232894825653326860651716059828558359411105064749319799937400850648822460374376346505053698348073101736543803 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (476094847036636346357500202748014340135408243580824365660908414655317315346685351817087625257594546409217810537341605875043323325641409575946410953263566543492433600301701361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P08AtanShifted.lo) = N3.frac (476094847036636346357500202748014340135408243580824365660908414655317315346685351817087625257594546409217810537341605875043323325641409575946410953263566543492433600301701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082P08AtanPositive.lo = N3.frac (476094847036293245087247203268033202639352730598426652659126871164072382193855520128684276679195490396905535458176821749358233730802282849672473659138931804330087093629937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6a756effdce904e
  have hBridge46 : q11EdgeS001G037082P08AtanPositive.hi = N3.frac (476094847036636346357500202748014340135408243580824365660908414655317315346685351817087625257594546409217810537341605875043323325641409575946410953263566543492433600301701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e8ecafbd4c635ac
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (476094847036293245087247203268033202639352730598426652659126871164072382193855520128684276679195490396905535458176821749358233730802282849672473659138931804330087093629937423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (476094847036293245087247203268033202639352730598426652659126871164072382193855520128684276679195490396905535458176821749358233730802282849672473659138931804330087093629937423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P08AtanShifted.hi) = q11EdgeS001G037082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (476094847036636346357500202748014340135408243580824365660908414655317315346685351817087625257594546409217810537341605875043323325641409575946410953263566543492433600301701361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (476094847036636346357500202748014340135408243580824365660908414655317315346685351817087625257594546409217810537341605875043323325641409575946410953263566543492433600301701361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P08AtanShifted.lo) = q11EdgeS001G037082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082P08AtanValue_exact : atanI q11EdgeS001G037082P08AtanArgument = q11EdgeS001G037082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082P08AtanArgument q11EdgeS001G037082P08AtanMagnitude q11EdgeS001G037082P08AtanPositive q11EdgeS001G037082P08AtanValue
    q11EdgeS001G037082P08AtanMagnitude_exact q11EdgeS001G037082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P08AtanArgument = N3.frac (89956325385011902711) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (0 : Int) * 10647044418750000000 ≤ (89956325385011902711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89956325385011902711 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P08AtanPositive.lo = N3.frac (476094847036293245087247203268033202639352730598426652659126871164072382193855520128684276679195490396905535458176821749358233730802282849672473659138931804330087093629937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d6a756effdce904e
  have hBridge10 : q11EdgeS001G037082P08AtanPositive.hi = N3.frac (476094847036636346357500202748014340135408243580824365660908414655317315346685351817087625257594546409217810537341605875043323325641409575946410953263566543492433600301701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e8ecafbd4c635ac
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1597575523397 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (476094847036293245087247203268033202639352730598426652659126871164072382193855520128684276679195490396905535458176821749358233730802282849672473659138931804330087093629937423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20980069923371896938506905659899812257766443318387036410503880997888179660451220073457419565429541682651516084686114481201562949915542721799225260140558328901416527748661248 rfl
  have hInt13 : (476094847036293245087247203268033202639352730598426652659126871164072382193855520128684276679195490396905535458176821749358233730802282849672473659138931804330087093629937423 : Int) * 1099511627776 < ((1597575523397 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 306686329927031904249813382992542862879119425490523749016773584948534813359656702870357916676393464448152240996482648626821084430327585122838960351555979271098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G037082P08AtanPositive.lo) = N3.frac (1597575523397) 1099511627776 := root129_rdn_cert (1597575523397 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1597575523399 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (476094847036636346357500202748014340135408243580824365660908414655317315346685351817087625257594546409217810537341605875043323325641409575946410953263566543492433600301701361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 70557506220856841330728631071522995655690432517980322995680870631701207088815515014323711522875605470198815571175182967147471229475196424691062726272803007319828135344603135 rfl
  have hInt17 : (476094847036636346357500202748014340135408243580824365660908414655317315346685351817087625257594546409217810537341605875043323325641409575946410953263566543492433600301701361 : Int) * 1099511627776 ≤ (1597575523399 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 257108893629546959857591657580919679481195436290930462431596595314721785931292407929491624718947400660604941509993580140875176150767931419947122885423734592680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G037082P08AtanPositive.hi) = N3.frac (1597575523399) 1099511627776 := root129_rup_cert (1597575523399 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082P08AtanValue.lo = N3.frac (1597575523397) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G037082P08AtanValue.hi = N3.frac (1597575523399) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1597575523397 : Int) * 1099511627776 = (1597575523397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082P08AtanPositive.lo) = q11EdgeS001G037082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1597575523399 : Int) * 1099511627776 = (1597575523399 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082P08AtanPositive.hi) = q11EdgeS001G037082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082P08 : EV := ⟨⟨((-862390071825 : Rat) / 1099511627776), ((-215597517437 : Rat) / 274877906944)⟩, ⟨((317614732331 : Rat) / 2199023255552), ((317614735949 : Rat) / 2199023255552)⟩, ⟨((1597575523397 : Rat) / 1099511627776), ((1597575523399 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G037082P08AtU_exact : edge q11EdgeS001G037082P08U q11EdgeS001G037082Y = q11EdgeS001G037082P08 := by
  refine q11Edge082_exact q11EdgeS001G037082P08U q11EdgeS001G037082Y q11EdgeS001G037082P08LogArgument q11EdgeS001G037082P08AtanArgument q11EdgeS001G037082P08LogValue q11EdgeS001G037082P08AtanValue q11EdgeS001G037082P08
    q11EdgeS001G037082P08LogArgument_exact q11EdgeS001G037082P08AtanArgument_exact q11EdgeS001G037082P08LogValue_exact q11EdgeS001G037082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P08U = N3.frac (89956325385011902711) (78401692340371445000) := rfl
  have hBridge5 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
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
  have hInt17 : 0 < (78401692340371445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78401692340371444999 rfl
  have hInt18 : (0 : Int) * 78401692340371445000 ≤ (89956325385011902711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89956325385011902711 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082P08LogValue.lo = N3.frac (317614732331) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G037082P08LogValue.hi = N3.frac (317614735949) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (317614732331 : Int) * (2199023255552 : Int) = (317614732331 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P08LogValue.lo) = N3.frac (317614732331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317614735949 : Int) * (2199023255552 : Int) = (317614735949 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P08LogValue.hi) = N3.frac (317614735949) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082P08AtanValue.lo = N3.frac (1597575523397) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G037082P08AtanValue.hi = N3.frac (1597575523399) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((317614732331 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881408523221 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1881408523221) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (89956325385011902711 : Int) * (-1881408523221 : Int) * (172407144731109917064838512640000 : Int) = (-169244597297002998127009836352131 : Int) * 78401692340371445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P08LogValue.lo) - (1 : Rat))) = N3.frac (-169244597297002998127009836352131) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (1597575523397 : Int) * (1077544654569436981655240704 : Int) = (212618219498945486131171875 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082P08AtanValue.lo) = N3.frac (212618219498945486131171875) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-169244597297002998127009836352131 : Int) * 1077544654569436981655240704 + (212618219498945486131171875 : Int) * 172407144731109917064838512640000) * (172407144731109917064838512640000 : Int) = (-135225682177171720346022336352131 : Int) * 172407144731109917064838512640000 * 1077544654569436981655240704 := rfl
  have hBridge57 : ((q11EdgeS001G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P08AtanValue.lo)) = N3.frac (-135225682177171720346022336352131) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317614735949 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881408519603 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1881408519603) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (89956325385011902711 : Int) * (-1881408519603 : Int) * (172407144731109917064838512640000 : Int) = (-169244596971541012884036772343733 : Int) * 78401692340371445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P08LogValue.hi) - (1 : Rat))) = N3.frac (-169244596971541012884036772343733) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (1597575523399 : Int) * (1077544654569436981655240704 : Int) = (212618219499211662241640625 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082P08AtanValue.hi) = N3.frac (212618219499211662241640625) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-169244596971541012884036772343733 : Int) * 1077544654569436981655240704 + (212618219499211662241640625 : Int) * 172407144731109917064838512640000) * (172407144731109917064838512640000 : Int) = (-135225681851667146925374272343733 : Int) * 172407144731109917064838512640000 * 1077544654569436981655240704 := rfl
  have hBridge77 : ((q11EdgeS001G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P08AtanValue.hi)) = N3.frac (-135225681851667146925374272343733) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172407144731109917064838512640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-862390071825 : Int) * 172407144731109917064838512640000 ≤ (-135225682177171720346022336352131 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 62941823986601088249636631609344 rfl
  have hInt80 : (-135225682177171720346022336352131 : Int) * 1099511627776 < ((-862390071825 : Int)+1) * 172407144731109917064838512640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 109465320744508828815201881030655 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P08AtanValue.lo))) = N3.frac (-862390071825) 1099511627776 := root129_rdn_cert (-862390071825 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172407144731109917064838512640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-862390069748 : Int)-1) * 172407144731109917064838512640000 < (-135225681851667146925374272343733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41772732471670488341608705032191 rfl
  have hInt84 : (-135225681851667146925374272343733 : Int) * 1099511627776 ≤ (-862390069748 : Int) * 172407144731109917064838512640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 130634412259439428723229807607808 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P08AtanValue.hi))) = N3.frac (-862390069748) 1099511627776 := root129_rup_cert (-862390069748 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082P08.g.lo = N3.frac (-862390071825) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-862390071825 : Int) * 1099511627776 = (-862390071825 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P08AtanValue.lo))) = q11EdgeS001G037082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082P08.g.hi = N3.frac (-215597517437) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-862390069748 : Int) * 274877906944 = (-215597517437 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P08AtanValue.hi))) = q11EdgeS001G037082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082P08.l.lo = N3.frac (317614732331) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (317614732331 : Int) * 2199023255552 = (317614732331 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P08LogValue.lo) = q11EdgeS001G037082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082P08.l.hi = N3.frac (317614735949) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317614735949 : Int) * 2199023255552 = (317614735949 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P08LogValue.hi) = q11EdgeS001G037082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082P08.a.lo = N3.frac (1597575523397) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1597575523397 : Int) * 1099511627776 = (1597575523397 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G037082P08AtanValue.lo = q11EdgeS001G037082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082P08.a.hi = N3.frac (1597575523399) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1597575523399 : Int) * 1099511627776 = (1597575523399 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G037082P08AtanValue.hi = q11EdgeS001G037082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082P08_exact : edge (q11EdgeS001G037082X - pinnedEdge 8) q11EdgeS001G037082Y = q11EdgeS001G037082P08 := by
  rw [q11EdgeS001G037082P08U_exact]
  exact q11EdgeS001G037082P08AtU_exact

end Li2Lean.P0.Q11Data
end
