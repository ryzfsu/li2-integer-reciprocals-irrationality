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
def q11EdgeS001G037082F04U : Rat := ((540766056342147711461 : Rat) / 78401692340371445000)
def q11EdgeS001G037082F04LogArgument : Rat := ((292541287246693708634798554589999710754521 : Rat) / 6146825361834258508822600571388025000000)
def q11EdgeS001G037082F04AtanArgument : Rat := ((540766056342147711461 : Rat) / 10647044418750000000)
theorem q11EdgeS001G037082F04U_exact : q11EdgeS001G037082X + frequencyEdge 4 = q11EdgeS001G037082F04U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 2 + (9 : Int) * 78401692340371445000) * (78401692340371445000 : Int) = (540766056342147711461 : Int) * 78401692340371445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G037082X + frequencyEdge 4) = N3.frac (540766056342147711461) (78401692340371445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082F04U = N3.frac (540766056342147711461) (78401692340371445000) := rfl
  have hInt9 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (540766056342147711461 : Int) * 78401692340371445000 = (540766056342147711461 : Int) * 78401692340371445000 := rfl
  have hBridge12 : (q11EdgeS001G037082X + frequencyEdge 4) = q11EdgeS001G037082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082F04LogArgument_exact : q11EdgeS001G037082F04U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082F04LogArgument := by
  have hBridge1 : q11EdgeS001G037082F04U = N3.frac (540766056342147711461) (78401692340371445000) := rfl
  have hInt2 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (540766056342147711461 : Int) * (540766056342147711461 : Int) * (6146825361834258508822600571388025000000 : Int) = (292427927691838873109446992089999710754521 : Int) * 78401692340371445000 * 78401692340371445000 := rfl
  have hBridge6 : (q11EdgeS001G037082F04U * q11EdgeS001G037082F04U) = N3.frac (292427927691838873109446992089999710754521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04U ^ 2) = (q11EdgeS001G037082F04U * q11EdgeS001G037082F04U) := pow_two q11EdgeS001G037082F04U
  have hBridge8 : (q11EdgeS001G037082F04U ^ 2) = N3.frac (292427927691838873109446992089999710754521) (6146825361834258508822600571388025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((292427927691838873109446992089999710754521 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 6146825361834258508822600571388025000000) * (6146825361834258508822600571388025000000 : Int) = (292541287246693708634798554589999710754521 : Int) * 6146825361834258508822600571388025000000 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082F04U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (292541287246693708634798554589999710754521) (6146825361834258508822600571388025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082F04LogArgument = N3.frac (292541287246693708634798554589999710754521) (6146825361834258508822600571388025000000) := rfl
  have hInt23 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (292541287246693708634798554589999710754521 : Int) * 6146825361834258508822600571388025000000 = (292541287246693708634798554589999710754521 : Int) * 6146825361834258508822600571388025000000 := rfl
  have hBridge26 : ((q11EdgeS001G037082F04U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082F04AtanArgument_exact : q11EdgeS001G037082F04U / q11EdgeS001G037082Y = q11EdgeS001G037082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G037082F04U = N3.frac (540766056342147711461) (78401692340371445000) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (540766056342147711461 : Int) * 15680338468074289 * (10647044418750000000 : Int) = (540766056342147711461 : Int) * 78401692340371445000 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082F04U / q11EdgeS001G037082Y) = N3.frac (540766056342147711461) (10647044418750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082F04AtanArgument = N3.frac (540766056342147711461) (10647044418750000000) := rfl
  have hInt10 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (540766056342147711461 : Int) * 10647044418750000000 = (540766056342147711461 : Int) * 10647044418750000000 := rfl
  have hBridge13 : (q11EdgeS001G037082F04U / q11EdgeS001G037082Y) = q11EdgeS001G037082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082F04LogK : Int := 6
def q11EdgeS001G037082F04LogDown : Rat := ((817628735155 : Rat) / 1099511627776)
def q11EdgeS001G037082F04LogUp : Rat := ((204407183789 : Rat) / 274877906944)
def q11EdgeS001G037082F04LogY : Rat := ((-281882892621 : Rat) / 1917140362931)
theorem q11EdgeS001G037082F04LogK_exact : logRed q11EdgeS001G037082F04LogArgument = q11EdgeS001G037082F04LogK := by
  have hBridge1 : q11EdgeS001G037082F04LogArgument = N3.frac (292541287246693708634798554589999710754521) (6146825361834258508822600571388025000000) := rfl
  have hInt2 : (6146825361834258508822600571388025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1779454386632966931952264642242969227881 : Int) * 292541287246693708634798554589999710754521 + (-84688249009736597355241553588143547539332 : Int) * 6146825361834258508822600571388025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082F04LogArgument.num = (292541287246693708634798554589999710754521 : Int) ∧ q11EdgeS001G037082F04LogArgument.den = (6146825361834258508822600571388025000000 : Nat) := N3.canonical hInt2 (1779454386632966931952264642242969227881) (-84688249009736597355241553588143547539332) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 292541287246693708634798554589999710754521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (292541287246693708634798554589999710754521 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 292541287246693708634798554589999710754521 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6146825361834258508822600571388025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6146825361834258508822600571388025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6146825361834258508822600571388025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (196698411578696272282323218284416800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (292541287246693708634798554589999710754521 : Int) * 1 * (196698411578696272282323218284416800000000 : Int) = (292541287246693708634798554589999710754521 : Int) * 6146825361834258508822600571388025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082F04LogArgument / pow2z (5 : Int)) = N3.frac (292541287246693708634798554589999710754521) (196698411578696272282323218284416800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (196698411578696272282323218284416800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196698411578696272282323218284416799999999 rfl
  have hInt41 : (4 : Int) * 196698411578696272282323218284416800000000 < (292541287246693708634798554589999710754521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90830215425296036775102790632331932263562 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G037082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (137 : Int) - 132 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G037082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 292541287246693708634798554589999710754521 : Int) - (Nat.log2 6146825361834258508822600571388025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G037082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G037082F04LogDown_exact : rdn (q11EdgeS001G037082F04LogArgument / pow2z q11EdgeS001G037082F04LogK) = q11EdgeS001G037082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G037082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G037082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F04LogArgument = N3.frac (292541287246693708634798554589999710754521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (393396823157392544564646436568833600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (292541287246693708634798554589999710754521 : Int) * 1 * (393396823157392544564646436568833600000000 : Int) = (292541287246693708634798554589999710754521 : Int) * 6146825361834258508822600571388025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F04LogArgument / pow2z q11EdgeS001G037082F04LogK) = N3.frac (292541287246693708634798554589999710754521) (393396823157392544564646436568833600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (393396823157392544564646436568833600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817628735155 : Int) * 393396823157392544564646436568833600000000 ≤ (292541287246693708634798554589999710754521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124509154926789413549223801407349861175296 rfl
  have hInt18 : (292541287246693708634798554589999710754521 : Int) * 1099511627776 < ((817628735155 : Int)+1) * 393396823157392544564646436568833600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268887668230603131015422635161483738824703 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082F04LogArgument / pow2z q11EdgeS001G037082F04LogK)) = N3.frac (817628735155) 1099511627776 := root129_rdn_cert (817628735155 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082F04LogDown = N3.frac (817628735155) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817628735155 : Int) * 1099511627776 = (817628735155 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082F04LogArgument / pow2z q11EdgeS001G037082F04LogK)) = q11EdgeS001G037082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082F04LogUp_exact : rup (q11EdgeS001G037082F04LogArgument / pow2z q11EdgeS001G037082F04LogK) = q11EdgeS001G037082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G037082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G037082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F04LogArgument = N3.frac (292541287246693708634798554589999710754521) (6146825361834258508822600571388025000000) := rfl
  have hInt10 : (6146825361834258508822600571388025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (393396823157392544564646436568833600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (292541287246693708634798554589999710754521 : Int) * 1 * (393396823157392544564646436568833600000000 : Int) = (292541287246693708634798554589999710754521 : Int) * 6146825361834258508822600571388025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F04LogArgument / pow2z q11EdgeS001G037082F04LogK) = N3.frac (292541287246693708634798554589999710754521) (393396823157392544564646436568833600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (393396823157392544564646436568833600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817628735156 : Int)-1) * 393396823157392544564646436568833600000000 < (292541287246693708634798554589999710754521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124509154926789413549223801407349861175295 rfl
  have hInt18 : (292541287246693708634798554589999710754521 : Int) * 1099511627776 ≤ (817628735156 : Int) * 393396823157392544564646436568833600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 268887668230603131015422635161483738824704 rfl
  have hBridge19 : (rup (q11EdgeS001G037082F04LogArgument / pow2z q11EdgeS001G037082F04LogK)) = N3.frac (817628735156) 1099511627776 := root129_rup_cert (817628735156 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082F04LogUp = N3.frac (204407183789) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817628735156 : Int) * 274877906944 = (204407183789 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082F04LogArgument / pow2z q11EdgeS001G037082F04LogK)) = q11EdgeS001G037082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082F04LogY_exact : logCoordinate q11EdgeS001G037082F04LogDown = q11EdgeS001G037082F04LogY := by
  have hBridge1 : q11EdgeS001G037082F04LogDown = N3.frac (817628735155) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((817628735155 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281882892621 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082F04LogDown - (1 : Rat)) = N3.frac (-281882892621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((817628735155 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1917140362931 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082F04LogDown + (1 : Rat)) = N3.frac (1917140362931) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-281882892621 : Int) * 1099511627776 * (1917140362931 : Int) = (-281882892621 : Int) * 1099511627776 * (1917140362931 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082F04LogDown - (1 : Rat)) / (q11EdgeS001G037082F04LogDown + (1 : Rat))) = N3.frac (-281882892621) (1917140362931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082F04LogDown = ((q11EdgeS001G037082F04LogDown - (1 : Rat)) / (q11EdgeS001G037082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082F04LogDown = N3.frac (-281882892621) (1917140362931) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hInt23 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-281882892621 : Int) * 1917140362931 = (-281882892621 : Int) * 1917140362931 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082F04LogDown = q11EdgeS001G037082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082F04LogH0 : Rat := ((23646479572818735588130804971531770056396669452981513304862808171638516031854870709200248329418186551728176862003284478319812 : Rat) / 23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035)
def q11EdgeS001G037082F04LogH1 : Rat := ((6471184380763115587250445670622908331727048713878081750491119706394603744700250759868664689220293091 : Rat) / 19161106531418494031269161448017063581800240164922491887208923264606266424692146867723913273137127305)
def q11EdgeS001G037082F04LogH2 : Rat := ((353012103648790667045174619014125868947089649793317107340306375880675133472 : Rat) / 1737766853484855081569206325425047428232695866296165753333939199177526437835)
def q11EdgeS001G037082F04LogH3 : Rat := ((13739926365723180999549850851041487874126692777941 : Rat) / 94561354234496683636056265505493773609290691193847)
def q11EdgeS001G037082F04LogH4 : Rat := ((3740438233576610030387740 : Rat) / 33078844540612857590196849)
def q11EdgeS001G037082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082F04LogP1 : Rat := ((79457965152382216249641 : Rat) / 3675427171179206398910761)
def q11EdgeS001G037082F04LogP2 : Rat := ((6313568226157186633993151510282353631232628881 : Rat) / 13508764890642383376579466500784824801327241599121)
def q11EdgeS001G037082F04LogP3 : Rat := ((501663284101185338807442392103275979405361300685759008246925002481721 : Rat) / 49650481528138716616263037869287069378077024751319021523826834262215041081)
def q11EdgeS001G037082F04LogP4 : Rat := ((39861143746341604151886813391751257323198739850656751329590955987939771999505750018275312161 : Rat) / 182486728870652324107325347123972034112383239665928494163894507281964442139925208264037269267972641)
def q11EdgeS001G037082F04LogP5 : Rat := ((3167285370730909487057528422083080300987427852723017190431583083228077131315855477855578828308259870497195979184201 : Rat) / 670716681670808486048275907543020041849290654791147771729422839747845726472126837748080947474348299383060932151925148489801)
def q11EdgeS001G037082F04LogP6 : Rat := ((251666050615186594727826860916267097346580072949344148368568533787414000764333307673480314384652229168511455160097019036133922008939121841 : Rat) / 2465170315976043908370808494536031700273219425267174963925311205862807605250092489469955987134088293953729795112322094077509064037062877110517648561)
theorem q11EdgeS001G037082F04LogH6_exact : hsum (q11EdgeS001G037082F04LogY ^ 2) 6 0 = q11EdgeS001G037082F04LogH6 := by
  have hBridge1 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hInt2 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281882892621 : Int) * (-281882892621 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1917140362931 * 1917140362931 := rfl
  have hBridge6 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04LogY ^ 2) = (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) := pow_two q11EdgeS001G037082F04LogY
  have hBridge8 : (q11EdgeS001G037082F04LogY ^ 2) = N3.frac (79457965152382216249641) (3675427171179206398910761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082F04LogH5_exact : hsum (q11EdgeS001G037082F04LogY ^ 2) 5 1 = q11EdgeS001G037082F04LogH5 := by
  have hBridge1 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hInt2 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281882892621 : Int) * (-281882892621 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1917140362931 * 1917140362931 := rfl
  have hBridge6 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04LogY ^ 2) = (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) := pow_two q11EdgeS001G037082F04LogY
  have hBridge8 : (q11EdgeS001G037082F04LogY ^ 2) = N3.frac (79457965152382216249641) (3675427171179206398910761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79457965152382216249641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3675427171179206398910761 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH6)) = q11EdgeS001G037082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F04LogY ^ 2) 5 0 q11EdgeS001G037082F04LogH6 q11EdgeS001G037082F04LogH5 q11EdgeS001G037082F04LogH6_exact hBridge32
theorem q11EdgeS001G037082F04LogH4_exact : hsum (q11EdgeS001G037082F04LogY ^ 2) 4 2 = q11EdgeS001G037082F04LogH4 := by
  have hBridge1 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hInt2 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281882892621 : Int) * (-281882892621 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1917140362931 * 1917140362931 := rfl
  have hBridge6 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04LogY ^ 2) = (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) := pow_two q11EdgeS001G037082F04LogY
  have hBridge8 : (q11EdgeS001G037082F04LogY ^ 2) = N3.frac (79457965152382216249641) (3675427171179206398910761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F04LogH4 = N3.frac (3740438233576610030387740) (33078844540612857590196849) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79457965152382216249641 : Int) * (1 : Int) * (3675427171179206398910761 : Int) = (7223451377489292386331 : Int) * 3675427171179206398910761 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH5) = N3.frac (7223451377489292386331) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33078844540612857590196849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3675427171179206398910761 + (7223451377489292386331 : Int) * 9) * (33078844540612857590196849 : Int) = (3740438233576610030387740 : Int) * 9 * 3675427171179206398910761 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH5)) = N3.frac (3740438233576610030387740) (33078844540612857590196849) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33078844540612857590196849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33078844540612857590196849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3740438233576610030387740 : Int) * 33078844540612857590196849 = (3740438233576610030387740 : Int) * 33078844540612857590196849 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH5)) = q11EdgeS001G037082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F04LogY ^ 2) 4 1 q11EdgeS001G037082F04LogH5 q11EdgeS001G037082F04LogH4 q11EdgeS001G037082F04LogH5_exact hBridge32
theorem q11EdgeS001G037082F04LogH3_exact : hsum (q11EdgeS001G037082F04LogY ^ 2) 3 3 = q11EdgeS001G037082F04LogH3 := by
  have hBridge1 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hInt2 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281882892621 : Int) * (-281882892621 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1917140362931 * 1917140362931 := rfl
  have hBridge6 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04LogY ^ 2) = (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) := pow_two q11EdgeS001G037082F04LogY
  have hBridge8 : (q11EdgeS001G037082F04LogY ^ 2) = N3.frac (79457965152382216249641) (3675427171179206398910761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F04LogH3 = N3.frac (13739926365723180999549850851041487874126692777941) (94561354234496683636056265505493773609290691193847) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F04LogH4 = N3.frac (3740438233576610030387740) (33078844540612857590196849) := rfl
  have hInt19 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33078844540612857590196849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13508764890642383376579466500784824801327241599121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79457965152382216249641 : Int) * (3740438233576610030387740 : Int) * (13508764890642383376579466500784824801327241599121 : Int) = (33023067868685374710054907179523296114207311260 : Int) * 3675427171179206398910761 * 33078844540612857590196849 := rfl
  have hBridge23 : ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH4) = N3.frac (33023067868685374710054907179523296114207311260) (13508764890642383376579466500784824801327241599121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13508764890642383376579466500784824801327241599121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (94561354234496683636056265505493773609290691193847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13508764890642383376579466500784824801327241599121 + (33023067868685374710054907179523296114207311260 : Int) * 7) * (94561354234496683636056265505493773609290691193847 : Int) = (13739926365723180999549850851041487874126692777941 : Int) * 7 * 13508764890642383376579466500784824801327241599121 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH4)) = N3.frac (13739926365723180999549850851041487874126692777941) (94561354234496683636056265505493773609290691193847) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (94561354234496683636056265505493773609290691193847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (94561354234496683636056265505493773609290691193847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13739926365723180999549850851041487874126692777941 : Int) * 94561354234496683636056265505493773609290691193847 = (13739926365723180999549850851041487874126692777941 : Int) * 94561354234496683636056265505493773609290691193847 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH4)) = q11EdgeS001G037082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F04LogY ^ 2) 3 2 q11EdgeS001G037082F04LogH4 q11EdgeS001G037082F04LogH3 q11EdgeS001G037082F04LogH4_exact hBridge32
theorem q11EdgeS001G037082F04LogH2_exact : hsum (q11EdgeS001G037082F04LogY ^ 2) 2 4 = q11EdgeS001G037082F04LogH2 := by
  have hBridge1 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hInt2 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281882892621 : Int) * (-281882892621 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1917140362931 * 1917140362931 := rfl
  have hBridge6 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04LogY ^ 2) = (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) := pow_two q11EdgeS001G037082F04LogY
  have hBridge8 : (q11EdgeS001G037082F04LogY ^ 2) = N3.frac (79457965152382216249641) (3675427171179206398910761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F04LogH2 = N3.frac (353012103648790667045174619014125868947089649793317107340306375880675133472) (1737766853484855081569206325425047428232695866296165753333939199177526437835) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F04LogH3 = N3.frac (13739926365723180999549850851041487874126692777941) (94561354234496683636056265505493773609290691193847) := rfl
  have hInt19 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (94561354234496683636056265505493773609290691193847 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (347553370696971016313841265085009485646539173259233150666787839835505287567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79457965152382216249641 : Int) * (13739926365723180999549850851041487874126692777941 : Int) * (347553370696971016313841265085009485646539173259233150666787839835505287567 : Int) = (1091746590363930146266670785823276660110095306816791334703707209033969181 : Int) * 3675427171179206398910761 * 94561354234496683636056265505493773609290691193847 := rfl
  have hBridge23 : ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH3) = N3.frac (1091746590363930146266670785823276660110095306816791334703707209033969181) (347553370696971016313841265085009485646539173259233150666787839835505287567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (347553370696971016313841265085009485646539173259233150666787839835505287567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1737766853484855081569206325425047428232695866296165753333939199177526437835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 347553370696971016313841265085009485646539173259233150666787839835505287567 + (1091746590363930146266670785823276660110095306816791334703707209033969181 : Int) * 5) * (1737766853484855081569206325425047428232695866296165753333939199177526437835 : Int) = (353012103648790667045174619014125868947089649793317107340306375880675133472 : Int) * 5 * 347553370696971016313841265085009485646539173259233150666787839835505287567 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH3)) = N3.frac (353012103648790667045174619014125868947089649793317107340306375880675133472) (1737766853484855081569206325425047428232695866296165753333939199177526437835) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1737766853484855081569206325425047428232695866296165753333939199177526437835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1737766853484855081569206325425047428232695866296165753333939199177526437835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353012103648790667045174619014125868947089649793317107340306375880675133472 : Int) * 1737766853484855081569206325425047428232695866296165753333939199177526437835 = (353012103648790667045174619014125868947089649793317107340306375880675133472 : Int) * 1737766853484855081569206325425047428232695866296165753333939199177526437835 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH3)) = q11EdgeS001G037082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F04LogY ^ 2) 2 3 q11EdgeS001G037082F04LogH3 q11EdgeS001G037082F04LogH2 q11EdgeS001G037082F04LogH3_exact hBridge32
theorem q11EdgeS001G037082F04LogH1_exact : hsum (q11EdgeS001G037082F04LogY ^ 2) 1 5 = q11EdgeS001G037082F04LogH1 := by
  have hBridge1 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hInt2 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281882892621 : Int) * (-281882892621 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1917140362931 * 1917140362931 := rfl
  have hBridge6 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04LogY ^ 2) = (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) := pow_two q11EdgeS001G037082F04LogY
  have hBridge8 : (q11EdgeS001G037082F04LogY ^ 2) = N3.frac (79457965152382216249641) (3675427171179206398910761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F04LogH1 = N3.frac (6471184380763115587250445670622908331727048713878081750491119706394603744700250759868664689220293091) (19161106531418494031269161448017063581800240164922491887208923264606266424692146867723913273137127305) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F04LogH2 = N3.frac (353012103648790667045174619014125868947089649793317107340306375880675133472) (1737766853484855081569206325425047428232695866296165753333939199177526437835) := rfl
  have hInt19 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1737766853484855081569206325425047428232695866296165753333939199177526437835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6387035510472831343756387149339021193933413388307497295736307754868755474897382289241304424379042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79457965152382216249641 : Int) * (353012103648790667045174619014125868947089649793317107340306375880675133472 : Int) * (6387035510472831343756387149339021193933413388307497295736307754868755474897382289241304424379042435 : Int) = (28049623430094747831352840427962379264545108523528151584937317175282756600956156875786754947083552 : Int) * 3675427171179206398910761 * 1737766853484855081569206325425047428232695866296165753333939199177526437835 := rfl
  have hBridge23 : ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH2) = N3.frac (28049623430094747831352840427962379264545108523528151584937317175282756600956156875786754947083552) (6387035510472831343756387149339021193933413388307497295736307754868755474897382289241304424379042435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6387035510472831343756387149339021193933413388307497295736307754868755474897382289241304424379042435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19161106531418494031269161448017063581800240164922491887208923264606266424692146867723913273137127305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6387035510472831343756387149339021193933413388307497295736307754868755474897382289241304424379042435 + (28049623430094747831352840427962379264545108523528151584937317175282756600956156875786754947083552 : Int) * 3) * (19161106531418494031269161448017063581800240164922491887208923264606266424692146867723913273137127305 : Int) = (6471184380763115587250445670622908331727048713878081750491119706394603744700250759868664689220293091 : Int) * 3 * 6387035510472831343756387149339021193933413388307497295736307754868755474897382289241304424379042435 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH2)) = N3.frac (6471184380763115587250445670622908331727048713878081750491119706394603744700250759868664689220293091) (19161106531418494031269161448017063581800240164922491887208923264606266424692146867723913273137127305) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19161106531418494031269161448017063581800240164922491887208923264606266424692146867723913273137127305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19161106531418494031269161448017063581800240164922491887208923264606266424692146867723913273137127305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6471184380763115587250445670622908331727048713878081750491119706394603744700250759868664689220293091 : Int) * 19161106531418494031269161448017063581800240164922491887208923264606266424692146867723913273137127305 = (6471184380763115587250445670622908331727048713878081750491119706394603744700250759868664689220293091 : Int) * 19161106531418494031269161448017063581800240164922491887208923264606266424692146867723913273137127305 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH2)) = q11EdgeS001G037082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F04LogY ^ 2) 1 4 q11EdgeS001G037082F04LogH2 q11EdgeS001G037082F04LogH1 q11EdgeS001G037082F04LogH2_exact hBridge32
theorem q11EdgeS001G037082F04LogH0_exact : hsum (q11EdgeS001G037082F04LogY ^ 2) 0 6 = q11EdgeS001G037082F04LogH0 := by
  have hBridge1 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hInt2 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281882892621 : Int) * (-281882892621 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1917140362931 * 1917140362931 := rfl
  have hBridge6 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04LogY ^ 2) = (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) := pow_two q11EdgeS001G037082F04LogY
  have hBridge8 : (q11EdgeS001G037082F04LogY ^ 2) = N3.frac (79457965152382216249641) (3675427171179206398910761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082F04LogH0 = N3.frac (23646479572818735588130804971531770056396669452981513304862808171638516031854870709200248329418186551728176862003284478319812) (23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082F04LogH1 = N3.frac (6471184380763115587250445670622908331727048713878081750491119706394603744700250759868664689220293091) (19161106531418494031269161448017063581800240164922491887208923264606266424692146867723913273137127305) := rfl
  have hInt19 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19161106531418494031269161448017063581800240164922491887208923264606266424692146867723913273137127305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79457965152382216249641 : Int) * (6471184380763115587250445670622908331727048713878081750491119706394603744700250759868664689220293091 : Int) * (23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035 : Int) = (171395714340438576441148207526068591671496535291341294333008780463915605330431388017415167815996073321044236685904281176777 : Int) * 3675427171179206398910761 * 19161106531418494031269161448017063581800240164922491887208923264606266424692146867723913273137127305 := rfl
  have hBridge23 : ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH1) = N3.frac (171395714340438576441148207526068591671496535291341294333008780463915605330431388017415167815996073321044236685904281176777) (23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035 + (171395714340438576441148207526068591671496535291341294333008780463915605330431388017415167815996073321044236685904281176777 : Int) * 1) * (23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035 : Int) = (23646479572818735588130804971531770056396669452981513304862808171638516031854870709200248329418186551728176862003284478319812 : Int) * 1 * 23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH1)) = N3.frac (23646479572818735588130804971531770056396669452981513304862808171638516031854870709200248329418186551728176862003284478319812) (23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23646479572818735588130804971531770056396669452981513304862808171638516031854870709200248329418186551728176862003284478319812 : Int) * 23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035 = (23646479572818735588130804971531770056396669452981513304862808171638516031854870709200248329418186551728176862003284478319812 : Int) * 23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082F04LogY ^ 2) * q11EdgeS001G037082F04LogH1)) = q11EdgeS001G037082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082F04LogY ^ 2) 0 5 q11EdgeS001G037082F04LogH1 q11EdgeS001G037082F04LogH0 q11EdgeS001G037082F04LogH1_exact hBridge32
theorem q11EdgeS001G037082F04LogP0_exact : (q11EdgeS001G037082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082F04LogP0 := by
  have hBridge1 : q11EdgeS001G037082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082F04LogP1_exact : (q11EdgeS001G037082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082F04LogP1 := by
  have hBridge1 : q11EdgeS001G037082F04LogP1 = N3.frac (79457965152382216249641) (3675427171179206398910761) := rfl
  have hBridge2 : q11EdgeS001G037082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hInt4 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281882892621 : Int) * (-281882892621 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1917140362931 * 1917140362931 := rfl
  have hBridge8 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F04LogY ^ 2) = (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) := pow_two q11EdgeS001G037082F04LogY
  have hBridge10 : (q11EdgeS001G037082F04LogY ^ 2) = N3.frac (79457965152382216249641) (3675427171179206398910761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79457965152382216249641 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1 * 3675427171179206398910761 := rfl
  have hBridge15 : (q11EdgeS001G037082F04LogP0 * (q11EdgeS001G037082F04LogY ^ 2)) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79457965152382216249641 : Int) * 3675427171179206398910761 = (79457965152382216249641 : Int) * 3675427171179206398910761 := rfl
  have hBridge19 : (q11EdgeS001G037082F04LogP0 * (q11EdgeS001G037082F04LogY ^ 2)) = q11EdgeS001G037082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F04LogY ^ 2) 0 q11EdgeS001G037082F04LogP0 q11EdgeS001G037082F04LogP1 q11EdgeS001G037082F04LogP0_exact hBridge19
theorem q11EdgeS001G037082F04LogP2_exact : (q11EdgeS001G037082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082F04LogP2 := by
  have hBridge1 : q11EdgeS001G037082F04LogP2 = N3.frac (6313568226157186633993151510282353631232628881) (13508764890642383376579466500784824801327241599121) := rfl
  have hBridge2 : q11EdgeS001G037082F04LogP1 = N3.frac (79457965152382216249641) (3675427171179206398910761) := rfl
  have hBridge3 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hInt4 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281882892621 : Int) * (-281882892621 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1917140362931 * 1917140362931 := rfl
  have hBridge8 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F04LogY ^ 2) = (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) := pow_two q11EdgeS001G037082F04LogY
  have hBridge10 : (q11EdgeS001G037082F04LogY ^ 2) = N3.frac (79457965152382216249641) (3675427171179206398910761) := hBridge9.trans hBridge8
  have hInt11 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13508764890642383376579466500784824801327241599121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79457965152382216249641 : Int) * (79457965152382216249641 : Int) * (13508764890642383376579466500784824801327241599121 : Int) = (6313568226157186633993151510282353631232628881 : Int) * 3675427171179206398910761 * 3675427171179206398910761 := rfl
  have hBridge15 : (q11EdgeS001G037082F04LogP1 * (q11EdgeS001G037082F04LogY ^ 2)) = N3.frac (6313568226157186633993151510282353631232628881) (13508764890642383376579466500784824801327241599121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13508764890642383376579466500784824801327241599121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13508764890642383376579466500784824801327241599121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6313568226157186633993151510282353631232628881 : Int) * 13508764890642383376579466500784824801327241599121 = (6313568226157186633993151510282353631232628881 : Int) * 13508764890642383376579466500784824801327241599121 := rfl
  have hBridge19 : (q11EdgeS001G037082F04LogP1 * (q11EdgeS001G037082F04LogY ^ 2)) = q11EdgeS001G037082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F04LogY ^ 2) 1 q11EdgeS001G037082F04LogP1 q11EdgeS001G037082F04LogP2 q11EdgeS001G037082F04LogP1_exact hBridge19
theorem q11EdgeS001G037082F04LogP3_exact : (q11EdgeS001G037082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082F04LogP3 := by
  have hBridge1 : q11EdgeS001G037082F04LogP3 = N3.frac (501663284101185338807442392103275979405361300685759008246925002481721) (49650481528138716616263037869287069378077024751319021523826834262215041081) := rfl
  have hBridge2 : q11EdgeS001G037082F04LogP2 = N3.frac (6313568226157186633993151510282353631232628881) (13508764890642383376579466500784824801327241599121) := rfl
  have hBridge3 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hInt4 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281882892621 : Int) * (-281882892621 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1917140362931 * 1917140362931 := rfl
  have hBridge8 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F04LogY ^ 2) = (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) := pow_two q11EdgeS001G037082F04LogY
  have hBridge10 : (q11EdgeS001G037082F04LogY ^ 2) = N3.frac (79457965152382216249641) (3675427171179206398910761) := hBridge9.trans hBridge8
  have hInt11 : (13508764890642383376579466500784824801327241599121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49650481528138716616263037869287069378077024751319021523826834262215041081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6313568226157186633993151510282353631232628881 : Int) * (79457965152382216249641 : Int) * (49650481528138716616263037869287069378077024751319021523826834262215041081 : Int) = (501663284101185338807442392103275979405361300685759008246925002481721 : Int) * 13508764890642383376579466500784824801327241599121 * 3675427171179206398910761 := rfl
  have hBridge15 : (q11EdgeS001G037082F04LogP2 * (q11EdgeS001G037082F04LogY ^ 2)) = N3.frac (501663284101185338807442392103275979405361300685759008246925002481721) (49650481528138716616263037869287069378077024751319021523826834262215041081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49650481528138716616263037869287069378077024751319021523826834262215041081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49650481528138716616263037869287069378077024751319021523826834262215041081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (501663284101185338807442392103275979405361300685759008246925002481721 : Int) * 49650481528138716616263037869287069378077024751319021523826834262215041081 = (501663284101185338807442392103275979405361300685759008246925002481721 : Int) * 49650481528138716616263037869287069378077024751319021523826834262215041081 := rfl
  have hBridge19 : (q11EdgeS001G037082F04LogP2 * (q11EdgeS001G037082F04LogY ^ 2)) = q11EdgeS001G037082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F04LogY ^ 2) 2 q11EdgeS001G037082F04LogP2 q11EdgeS001G037082F04LogP3 q11EdgeS001G037082F04LogP2_exact hBridge19
theorem q11EdgeS001G037082F04LogP4_exact : (q11EdgeS001G037082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082F04LogP4 := by
  have hBridge1 : q11EdgeS001G037082F04LogP4 = N3.frac (39861143746341604151886813391751257323198739850656751329590955987939771999505750018275312161) (182486728870652324107325347123972034112383239665928494163894507281964442139925208264037269267972641) := rfl
  have hBridge2 : q11EdgeS001G037082F04LogP3 = N3.frac (501663284101185338807442392103275979405361300685759008246925002481721) (49650481528138716616263037869287069378077024751319021523826834262215041081) := rfl
  have hBridge3 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hInt4 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281882892621 : Int) * (-281882892621 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1917140362931 * 1917140362931 := rfl
  have hBridge8 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F04LogY ^ 2) = (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) := pow_two q11EdgeS001G037082F04LogY
  have hBridge10 : (q11EdgeS001G037082F04LogY ^ 2) = N3.frac (79457965152382216249641) (3675427171179206398910761) := hBridge9.trans hBridge8
  have hInt11 : (49650481528138716616263037869287069378077024751319021523826834262215041081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182486728870652324107325347123972034112383239665928494163894507281964442139925208264037269267972641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (501663284101185338807442392103275979405361300685759008246925002481721 : Int) * (79457965152382216249641 : Int) * (182486728870652324107325347123972034112383239665928494163894507281964442139925208264037269267972641 : Int) = (39861143746341604151886813391751257323198739850656751329590955987939771999505750018275312161 : Int) * 49650481528138716616263037869287069378077024751319021523826834262215041081 * 3675427171179206398910761 := rfl
  have hBridge15 : (q11EdgeS001G037082F04LogP3 * (q11EdgeS001G037082F04LogY ^ 2)) = N3.frac (39861143746341604151886813391751257323198739850656751329590955987939771999505750018275312161) (182486728870652324107325347123972034112383239665928494163894507281964442139925208264037269267972641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182486728870652324107325347123972034112383239665928494163894507281964442139925208264037269267972641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182486728870652324107325347123972034112383239665928494163894507281964442139925208264037269267972641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39861143746341604151886813391751257323198739850656751329590955987939771999505750018275312161 : Int) * 182486728870652324107325347123972034112383239665928494163894507281964442139925208264037269267972641 = (39861143746341604151886813391751257323198739850656751329590955987939771999505750018275312161 : Int) * 182486728870652324107325347123972034112383239665928494163894507281964442139925208264037269267972641 := rfl
  have hBridge19 : (q11EdgeS001G037082F04LogP3 * (q11EdgeS001G037082F04LogY ^ 2)) = q11EdgeS001G037082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F04LogY ^ 2) 3 q11EdgeS001G037082F04LogP3 q11EdgeS001G037082F04LogP4 q11EdgeS001G037082F04LogP3_exact hBridge19
theorem q11EdgeS001G037082F04LogP5_exact : (q11EdgeS001G037082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082F04LogP5 := by
  have hBridge1 : q11EdgeS001G037082F04LogP5 = N3.frac (3167285370730909487057528422083080300987427852723017190431583083228077131315855477855578828308259870497195979184201) (670716681670808486048275907543020041849290654791147771729422839747845726472126837748080947474348299383060932151925148489801) := rfl
  have hBridge2 : q11EdgeS001G037082F04LogP4 = N3.frac (39861143746341604151886813391751257323198739850656751329590955987939771999505750018275312161) (182486728870652324107325347123972034112383239665928494163894507281964442139925208264037269267972641) := rfl
  have hBridge3 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hInt4 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281882892621 : Int) * (-281882892621 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1917140362931 * 1917140362931 := rfl
  have hBridge8 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F04LogY ^ 2) = (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) := pow_two q11EdgeS001G037082F04LogY
  have hBridge10 : (q11EdgeS001G037082F04LogY ^ 2) = N3.frac (79457965152382216249641) (3675427171179206398910761) := hBridge9.trans hBridge8
  have hInt11 : (182486728870652324107325347123972034112383239665928494163894507281964442139925208264037269267972641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (670716681670808486048275907543020041849290654791147771729422839747845726472126837748080947474348299383060932151925148489801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39861143746341604151886813391751257323198739850656751329590955987939771999505750018275312161 : Int) * (79457965152382216249641 : Int) * (670716681670808486048275907543020041849290654791147771729422839747845726472126837748080947474348299383060932151925148489801 : Int) = (3167285370730909487057528422083080300987427852723017190431583083228077131315855477855578828308259870497195979184201 : Int) * 182486728870652324107325347123972034112383239665928494163894507281964442139925208264037269267972641 * 3675427171179206398910761 := rfl
  have hBridge15 : (q11EdgeS001G037082F04LogP4 * (q11EdgeS001G037082F04LogY ^ 2)) = N3.frac (3167285370730909487057528422083080300987427852723017190431583083228077131315855477855578828308259870497195979184201) (670716681670808486048275907543020041849290654791147771729422839747845726472126837748080947474348299383060932151925148489801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (670716681670808486048275907543020041849290654791147771729422839747845726472126837748080947474348299383060932151925148489801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (670716681670808486048275907543020041849290654791147771729422839747845726472126837748080947474348299383060932151925148489801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3167285370730909487057528422083080300987427852723017190431583083228077131315855477855578828308259870497195979184201 : Int) * 670716681670808486048275907543020041849290654791147771729422839747845726472126837748080947474348299383060932151925148489801 = (3167285370730909487057528422083080300987427852723017190431583083228077131315855477855578828308259870497195979184201 : Int) * 670716681670808486048275907543020041849290654791147771729422839747845726472126837748080947474348299383060932151925148489801 := rfl
  have hBridge19 : (q11EdgeS001G037082F04LogP4 * (q11EdgeS001G037082F04LogY ^ 2)) = q11EdgeS001G037082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F04LogY ^ 2) 4 q11EdgeS001G037082F04LogP4 q11EdgeS001G037082F04LogP5 q11EdgeS001G037082F04LogP4_exact hBridge19
theorem q11EdgeS001G037082F04LogP6_exact : (q11EdgeS001G037082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082F04LogP6 := by
  have hBridge1 : q11EdgeS001G037082F04LogP6 = N3.frac (251666050615186594727826860916267097346580072949344148368568533787414000764333307673480314384652229168511455160097019036133922008939121841) (2465170315976043908370808494536031700273219425267174963925311205862807605250092489469955987134088293953729795112322094077509064037062877110517648561) := rfl
  have hBridge2 : q11EdgeS001G037082F04LogP5 = N3.frac (3167285370730909487057528422083080300987427852723017190431583083228077131315855477855578828308259870497195979184201) (670716681670808486048275907543020041849290654791147771729422839747845726472126837748080947474348299383060932151925148489801) := rfl
  have hBridge3 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hInt4 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281882892621 : Int) * (-281882892621 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1917140362931 * 1917140362931 := rfl
  have hBridge8 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F04LogY ^ 2) = (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) := pow_two q11EdgeS001G037082F04LogY
  have hBridge10 : (q11EdgeS001G037082F04LogY ^ 2) = N3.frac (79457965152382216249641) (3675427171179206398910761) := hBridge9.trans hBridge8
  have hInt11 : (670716681670808486048275907543020041849290654791147771729422839747845726472126837748080947474348299383060932151925148489801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2465170315976043908370808494536031700273219425267174963925311205862807605250092489469955987134088293953729795112322094077509064037062877110517648561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3167285370730909487057528422083080300987427852723017190431583083228077131315855477855578828308259870497195979184201 : Int) * (79457965152382216249641 : Int) * (2465170315976043908370808494536031700273219425267174963925311205862807605250092489469955987134088293953729795112322094077509064037062877110517648561 : Int) = (251666050615186594727826860916267097346580072949344148368568533787414000764333307673480314384652229168511455160097019036133922008939121841 : Int) * 670716681670808486048275907543020041849290654791147771729422839747845726472126837748080947474348299383060932151925148489801 * 3675427171179206398910761 := rfl
  have hBridge15 : (q11EdgeS001G037082F04LogP5 * (q11EdgeS001G037082F04LogY ^ 2)) = N3.frac (251666050615186594727826860916267097346580072949344148368568533787414000764333307673480314384652229168511455160097019036133922008939121841) (2465170315976043908370808494536031700273219425267174963925311205862807605250092489469955987134088293953729795112322094077509064037062877110517648561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2465170315976043908370808494536031700273219425267174963925311205862807605250092489469955987134088293953729795112322094077509064037062877110517648561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2465170315976043908370808494536031700273219425267174963925311205862807605250092489469955987134088293953729795112322094077509064037062877110517648561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (251666050615186594727826860916267097346580072949344148368568533787414000764333307673480314384652229168511455160097019036133922008939121841 : Int) * 2465170315976043908370808494536031700273219425267174963925311205862807605250092489469955987134088293953729795112322094077509064037062877110517648561 = (251666050615186594727826860916267097346580072949344148368568533787414000764333307673480314384652229168511455160097019036133922008939121841 : Int) * 2465170315976043908370808494536031700273219425267174963925311205862807605250092489469955987134088293953729795112322094077509064037062877110517648561 := rfl
  have hBridge19 : (q11EdgeS001G037082F04LogP5 * (q11EdgeS001G037082F04LogY ^ 2)) = q11EdgeS001G037082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F04LogY ^ 2) 5 q11EdgeS001G037082F04LogP5 q11EdgeS001G037082F04LogP6 q11EdgeS001G037082F04LogP5_exact hBridge19
def q11EdgeS001G037082F04LogPositive : QI := ⟨((4247050647925 : Rat) / 1099511627776), ((4247050647995 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082F04LogPositive_exact : logPos q11EdgeS001G037082F04LogArgument q11EdgeS001G037082F04LogK = q11EdgeS001G037082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082F04LogArgument q11EdgeS001G037082F04LogK q11EdgeS001G037082F04LogDown q11EdgeS001G037082F04LogUp q11EdgeS001G037082F04LogY q11EdgeS001G037082F04LogH0 q11EdgeS001G037082F04LogP6 q11EdgeS001G037082F04LogPositive
    q11EdgeS001G037082F04LogDown_exact q11EdgeS001G037082F04LogUp_exact q11EdgeS001G037082F04LogY_exact q11EdgeS001G037082F04LogH0_exact q11EdgeS001G037082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F04LogDown = N3.frac (817628735155) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082F04LogUp = N3.frac (204407183789) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G037082F04LogY = N3.frac (-281882892621) (1917140362931) := rfl
  have hBridge7 : q11EdgeS001G037082F04LogH0 = N3.frac (23646479572818735588130804971531770056396669452981513304862808171638516031854870709200248329418186551728176862003284478319812) (23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035) := rfl
  have hBridge8 : q11EdgeS001G037082F04LogP6 = N3.frac (251666050615186594727826860916267097346580072949344148368568533787414000764333307673480314384652229168511455160097019036133922008939121841) (2465170315976043908370808494536031700273219425267174963925311205862807605250092489469955987134088293953729795112322094077509064037062877110517648561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (817628735155 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 817628735154 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1917140362931 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917140362930 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-281882892621 : Int) * 1 < (0 : Int) * 1917140362931 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281882892620 rfl
  have hBridge16 : q11EdgeS001G037082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G037082F04LogY) = N3.frac (281882892621) (1917140362931) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-281882892621) (1917140362931))
  have hInt18 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (45005030788278742174377521318084709523436456301592268558478917558387096300095970999153744043640845627218042760080013110212910449218835585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-281882892621 : Int) * (23646479572818735588130804971531770056396669452981513304862808171638516031854870709200248329418186551728176862003284478319812 : Int) * (45005030788278742174377521318084709523436456301592268558478917558387096300095970999153744043640845627218042760080013110212910449218835585 : Int) = (-6665538062289533594086066979892582900697325489596818723212725792982501152235133535577331716627921315165339940372168573551539568492907252 : Int) * 1917140362931 * 23475083858478297011689656764005701464725172917690172010529799391174600426524439321182833161602190478407132625317380197143035 := rfl
  have hBridge22 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogH0) = N3.frac (-6665538062289533594086066979892582900697325489596818723212725792982501152235133535577331716627921315165339940372168573551539568492907252) (45005030788278742174377521318084709523436456301592268558478917558387096300095970999153744043640845627218042760080013110212910449218835585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (45005030788278742174377521318084709523436456301592268558478917558387096300095970999153744043640845627218042760080013110212910449218835585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (45005030788278742174377521318084709523436456301592268558478917558387096300095970999153744043640845627218042760080013110212910449218835585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6665538062289533594086066979892582900697325489596818723212725792982501152235133535577331716627921315165339940372168573551539568492907252 : Int) * (45005030788278742174377521318084709523436456301592268558478917558387096300095970999153744043640845627218042760080013110212910449218835585 : Int) = (-13331076124579067188172133959785165801394650979193637446425451585965002304470267071154663433255842630330679880744337147103079136985814504 : Int) * 1 * 45005030788278742174377521318084709523436456301592268558478917558387096300095970999153744043640845627218042760080013110212910449218835585 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogH0)) = N3.frac (-13331076124579067188172133959785165801394650979193637446425451585965002304470267071154663433255842630330679880744337147103079136985814504) (45005030788278742174377521318084709523436456301592268558478917558387096300095970999153744043640845627218042760080013110212910449218835585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2465170315976043908370808494536031700273219425267174963925311205862807605250092489469955987134088293953729795112322094077509064037062877110517648561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4726077514257040765995603506140705544318320900816511041980847957584944227323789296283748716994842398432252152322745449349925652672456844258924857359516249892291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281882892621 : Int) * (251666050615186594727826860916267097346580072949344148368568533787414000764333307673480314384652229168511455160097019036133922008939121841 : Int) * (4726077514257040765995603506140705544318320900816511041980847957584944227323789296283748716994842398432252152322745449349925652672456844258924857359516249892291 : Int) = (70940354321911793873542663756339619873501384724758323346951896341077031218724577693577406789046246005135798629302084380904731256621375084032638835261 : Int) * 1917140362931 * 2465170315976043908370808494536031700273219425267174963925311205862807605250092489469955987134088293953729795112322094077509064037062877110517648561 := rfl
  have hBridge32 : ((-q11EdgeS001G037082F04LogY) * q11EdgeS001G037082F04LogP6) = N3.frac (70940354321911793873542663756339619873501384724758323346951896341077031218724577693577406789046246005135798629302084380904731256621375084032638835261) (4726077514257040765995603506140705544318320900816511041980847957584944227323789296283748716994842398432252152322745449349925652672456844258924857359516249892291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1917140362931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-281882892621 : Int) * (-281882892621 : Int) * (3675427171179206398910761 : Int) = (79457965152382216249641 : Int) * 1917140362931 * 1917140362931 := rfl
  have hBridge37 : (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) = N3.frac (79457965152382216249641) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G037082F04LogY ^ 2) = (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogY) := pow_two q11EdgeS001G037082F04LogY
  have hBridge39 : (q11EdgeS001G037082F04LogY ^ 2) = N3.frac (79457965152382216249641) (3675427171179206398910761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3675427171179206398910761 - (79457965152382216249641 : Int) * 1) * (3675427171179206398910761 : Int) = (3595969206026824182661120 : Int) * 1 * 3675427171179206398910761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G037082F04LogY ^ 2)) = N3.frac (3595969206026824182661120) (3675427171179206398910761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4726077514257040765995603506140705544318320900816511041980847957584944227323789296283748716994842398432252152322745449349925652672456844258924857359516249892291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3675427171179206398910761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4623905852312556736285976208000130478302916662622182926667870446625340058286639989469488391143024892069839956020263143832813460422896998711442933421362087198720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3595969206026824182661120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (70940354321911793873542663756339619873501384724758323346951896341077031218724577693577406789046246005135798629302084380904731256621375084032638835261 : Int) * 3675427171179206398910761 * (4623905852312556736285976208000130478302916662622182926667870446625340058286639989469488391143024892069839956020263143832813460422896998711442933421362087198720 : Int) = (70940354321911793873542663756339619873501384724758323346951896341077031218724577693577406789046246005135798629302084380904731256621375084032638835261 : Int) * 4726077514257040765995603506140705544318320900816511041980847957584944227323789296283748716994842398432252152322745449349925652672456844258924857359516249892291 * (3595969206026824182661120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G037082F04LogY) * q11EdgeS001G037082F04LogP6) / ((1 : Rat) - (q11EdgeS001G037082F04LogY ^ 2))) = N3.frac (70940354321911793873542663756339619873501384724758323346951896341077031218724577693577406789046246005135798629302084380904731256621375084032638835261) (4623905852312556736285976208000130478302916662622182926667870446625340058286639989469488391143024892069839956020263143832813460422896998711442933421362087198720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4623905852312556736285976208000130478302916662622182926667870446625340058286639989469488391143024892069839956020263143832813460422896998711442933421362087198720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2311952926156278368142988104000065239151458331311091463333935223312670029143319994734744195571512446034919978010131571916406730211448499355721466710681043599360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (70940354321911793873542663756339619873501384724758323346951896341077031218724577693577406789046246005135798629302084380904731256621375084032638835261 : Int) * (2311952926156278368142988104000065239151458331311091463333935223312670029143319994734744195571512446034919978010131571916406730211448499355721466710681043599360 : Int) = (70940354321911793873542663756339619873501384724758323346951896341077031218724577693577406789046246005135798629302084380904731256621375084032638835261 : Int) * 1 * 4623905852312556736285976208000130478302916662622182926667870446625340058286639989469488391143024892069839956020263143832813460422896998711442933421362087198720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G037082F04LogY) * q11EdgeS001G037082F04LogP6) / ((1 : Rat) - (q11EdgeS001G037082F04LogY ^ 2)))) = N3.frac (70940354321911793873542663756339619873501384724758323346951896341077031218724577693577406789046246005135798629302084380904731256621375084032638835261) (2311952926156278368142988104000065239151458331311091463333935223312670029143319994734744195571512446034919978010131571916406730211448499355721466710681043599360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G037082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G037082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G037082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G037082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((204407183789 : Int) * 1099511627776 - (817628735155 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G037082F04LogUp - q11EdgeS001G037082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817628735155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (817628735155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (817628735155 : Int) = (1 : Int) * 1099511627776 * (817628735155 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G037082F04LogUp - q11EdgeS001G037082F04LogDown) / q11EdgeS001G037082F04LogDown) = N3.frac (1) (817628735155) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (45005030788278742174377521318084709523436456301592268558478917558387096300095970999153744043640845627218042760080013110212910449218835585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2311952926156278368142988104000065239151458331311091463333935223312670029143319994734744195571512446034919978010131571916406730211448499355721466710681043599360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3236734096618789715400183345600091334812041663835528048667509312637738040800647992628641873800117424448887969214184200682969422296027899098010053394953461039104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13331076124579067188172133959785165801394650979193637446425451585965002304470267071154663433255842630330679880744337147103079136985814504 : Int) * 2311952926156278368142988104000065239151458331311091463333935223312670029143319994734744195571512446034919978010131571916406730211448499355721466710681043599360 - (70940354321911793873542663756339619873501384724758323346951896341077031218724577693577406789046246005135798629302084380904731256621375084032638835261 : Int) * 45005030788278742174377521318084709523436456301592268558478917558387096300095970999153744043640845627218042760080013110212910449218835585) * (3236734096618789715400183345600091334812041663835528048667509312637738040800647992628641873800117424448887969214184200682969422296027899098010053394953461039104 : Int) = (-958762784643031306888816626739395110569465386745862373710357626230601439516488342714748263777386150032971486656666924019695081378126514907987163571997642627055 : Int) * 45005030788278742174377521318084709523436456301592268558478917558387096300095970999153744043640845627218042760080013110212910449218835585 * 2311952926156278368142988104000065239151458331311091463333935223312670029143319994734744195571512446034919978010131571916406730211448499355721466710681043599360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082F04LogY) * q11EdgeS001G037082F04LogP6) / ((1 : Rat) - (q11EdgeS001G037082F04LogY ^ 2))))) = N3.frac (-958762784643031306888816626739395110569465386745862373710357626230601439516488342714748263777386150032971486656666924019695081378126514907987163571997642627055) (3236734096618789715400183345600091334812041663835528048667509312637738040800647992628641873800117424448887969214184200682969422296027899098010053394953461039104) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G037082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3236734096618789715400183345600091334812041663835528048667509312637738040800647992628641873800117424448887969214184200682969422296027899098010053394953461039104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1543395088490862710666743920135541598707218963544620537122492462462300320053409572901078164005335533356136307341663456288799964092267941998486544320561152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-958762784643031306888816626739395110569465386745862373710357626230601439516488342714748263777386150032971486656666924019695081378126514907987163571997642627055 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 3236734096618789715400183345600091334812041663835528048667509312637738040800647992628641873800117424448887969214184200682969422296027899098010053394953461039104) * (1543395088490862710666743920135541598707218963544620537122492462462300320053409572901078164005335533356136307341663456288799964092267941998486544320561152000000000000000000000 : Int) = (5961626002844954920748517228264568037423319815313100056038687187716093963413085718625610548223822767128764874643115430804854273198198071097406669781288638696287768481949263429 : Int) * 3236734096618789715400183345600091334812041663835528048667509312637738040800647992628641873800117424448887969214184200682969422296027899098010053394953461039104 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082F04LogY) * q11EdgeS001G037082F04LogP6) / ((1 : Rat) - (q11EdgeS001G037082F04LogY ^ 2))))) + ((q11EdgeS001G037082F04LogK : Rat) * L2.lo)) = N3.frac (5961626002844954920748517228264568037423319815313100056038687187716093963413085718625610548223822767128764874643115430804854273198198071097406669781288638696287768481949263429) (1543395088490862710666743920135541598707218963544620537122492462462300320053409572901078164005335533356136307341663456288799964092267941998486544320561152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (45005030788278742174377521318084709523436456301592268558478917558387096300095970999153744043640845627218042760080013110212910449218835585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2311952926156278368142988104000065239151458331311091463333935223312670029143319994734744195571512446034919978010131571916406730211448499355721466710681043599360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (16183670483093948577000916728000456674060208319177640243337546563188690204003239963143209369000587122244439846070921003414847111480139495490050266974767305195520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13331076124579067188172133959785165801394650979193637446425451585965002304470267071154663433255842630330679880744337147103079136985814504 : Int) * 2311952926156278368142988104000065239151458331311091463333935223312670029143319994734744195571512446034919978010131571916406730211448499355721466710681043599360 + (70940354321911793873542663756339619873501384724758323346951896341077031218724577693577406789046246005135798629302084380904731256621375084032638835261 : Int) * 45005030788278742174377521318084709523436456301592268558478917558387096300095970999153744043640845627218042760080013110212910449218835585) * (16183670483093948577000916728000456674060208319177640243337546563188690204003239963143209369000587122244439846070921003414847111480139495490050266974767305195520 : Int) = (-4793813922221991573937318019467378260258572255500292482405171604295680648807363276511597231176847055118209989211433439288246225557966336947236566683531269441621 : Int) * 45005030788278742174377521318084709523436456301592268558478917558387096300095970999153744043640845627218042760080013110212910449218835585 * 2311952926156278368142988104000065239151458331311091463333935223312670029143319994734744195571512446034919978010131571916406730211448499355721466710681043599360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F04LogY) * q11EdgeS001G037082F04LogP6) / ((1 : Rat) - (q11EdgeS001G037082F04LogY ^ 2))))) = N3.frac (-4793813922221991573937318019467378260258572255500292482405171604295680648807363276511597231176847055118209989211433439288246225557966336947236566683531269441621) (16183670483093948577000916728000456674060208319177640243337546563188690204003239963143209369000587122244439846070921003414847111480139495490050266974767305195520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (16183670483093948577000916728000456674060208319177640243337546563188690204003239963143209369000587122244439846070921003414847111480139495490050266974767305195520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817628735155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (16183670483093948577000916728000456674060208319177640243337546563188690204003239963143209369000587122244439846070921003414847111480139495490050266974767305195520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4793813922221991573937318019467378260258572255500292482405171604295680648807363276511597231176847055118209989211433439288246225557966336947236566683531269441621 : Int) * 817628735155 + (1 : Int) * 16183670483093948577000916728000456674060208319177640243337546563188690204003239963143209369000587122244439846070921003414847111480139495490050266974767305195520) * (16183670483093948577000916728000456674060208319177640243337546563188690204003239963143209369000587122244439846070921003414847111480139495490050266974767305195520 : Int) = (-4793813922202198152073266276975631200216975671486384583489385681102324768930882995001984195953527526225446624988591982534001286739240889884056118162850204158037 : Int) * 16183670483093948577000916728000456674060208319177640243337546563188690204003239963143209369000587122244439846070921003414847111480139495490050266974767305195520 * 817628735155 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F04LogY) * q11EdgeS001G037082F04LogP6) / ((1 : Rat) - (q11EdgeS001G037082F04LogY ^ 2))))) + ((q11EdgeS001G037082F04LogUp - q11EdgeS001G037082F04LogDown) / q11EdgeS001G037082F04LogDown)) = N3.frac (-4793813922202198152073266276975631200216975671486384583489385681102324768930882995001984195953527526225446624988591982534001286739240889884056118162850204158037) (16183670483093948577000916728000456674060208319177640243337546563188690204003239963143209369000587122244439846070921003414847111480139495490050266974767305195520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G037082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (16183670483093948577000916728000456674060208319177640243337546563188690204003239963143209369000587122244439846070921003414847111480139495490050266974767305195520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1543395088490862710666743920135541598707218963544620537122492462462300320053409572901078164005335533356136307341663456288799964092267941998486544320561152000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4793813922202198152073266276975631200216975671486384583489385681102324768930882995001984195953527526225446624988591982534001286739240889884056118162850204158037 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 16183670483093948577000916728000456674060208319177640243337546563188690204003239963143209369000587122244439846070921003414847111480139495490050266974767305195520) * (1543395088490862710666743920135541598707218963544620537122492462462300320053409572901078164005335533356136307341663456288799964092267941998486544320561152000000000000000000000 : Int) = (5961626002941558160043324555498827456301146197245447356101511789839902659216879053391129620199284980999602092404035589219498586936812841097518133553682708935371850284493724091 : Int) * 16183670483093948577000916728000456674060208319177640243337546563188690204003239963143209369000587122244439846070921003414847111480139495490050266974767305195520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F04LogY) * q11EdgeS001G037082F04LogP6) / ((1 : Rat) - (q11EdgeS001G037082F04LogY ^ 2))))) + ((q11EdgeS001G037082F04LogUp - q11EdgeS001G037082F04LogDown) / q11EdgeS001G037082F04LogDown)) + ((q11EdgeS001G037082F04LogK : Rat) * L2.hi)) = N3.frac (5961626002941558160043324555498827456301146197245447356101511789839902659216879053391129620199284980999602092404035589219498586936812841097518133553682708935371850284493724091) (1543395088490862710666743920135541598707218963544620537122492462462300320053409572901078164005335533356136307341663456288799964092267941998486544320561152000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1543395088490862710666743920135541598707218963544620537122492462462300320053409572901078164005335533356136307341663456288799964092267941998486544320561152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247050647925 : Int) * 1543395088490862710666743920135541598707218963544620537122492462462300320053409572901078164005335533356136307341663456288799964092267941998486544320561152000000000000000000000 ≤ (5961626002844954920748517228264568037423319815313100056038687187716093963413085718625610548223822767128764874643115430804854273198198071097406669781288638696287768481949263429 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 403606082126679225848557802531413419714726877510640404356830296121269990142237029481426169872699241195718017466012307836873074994388717430511538666097212106663106264017403904 rfl
  have hInt115 : (5961626002844954920748517228264568037423319815313100056038687187716093963413085718625610548223822767128764874643115430804854273198198071097406669781288638696287768481949263429 : Int) * 1099511627776 < ((4247050647925 : Int)+1) * 1543395088490862710666743920135541598707218963544620537122492462462300320053409572901078164005335533356136307341663456288799964092267941998486544320561152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1139789006364183484818186117604128178992492086033980132765662166341030329911172543419651994132636292160418289875651148451926889097879224567975005654463939893336893735982596095 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082F04LogY) * q11EdgeS001G037082F04LogP6) / ((1 : Rat) - (q11EdgeS001G037082F04LogY ^ 2))))) + ((q11EdgeS001G037082F04LogK : Rat) * L2.lo))) = N3.frac (4247050647925) 1099511627776 := root129_rdn_cert (4247050647925 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1543395088490862710666743920135541598707218963544620537122492462462300320053409572901078164005335533356136307341663456288799964092267941998486544320561152000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247050647995 : Int)-1) * 1543395088490862710666743920135541598707218963544620537122492462462300320053409572901078164005335533356136307341663456288799964092267941998486544320561152000000000000000000000 < (5961626002941558160043324555498827456301146197245447356101511789839902659216879053391129620199284980999602092404035589219498586936812841097518133553682708935371850284493724091 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 125729861725202901475697037397751580068474593566808688433296194274978129992142604620395556609422555854614188948586778716441502846307953357997721652794002152663267351635951615 rfl
  have hInt119 : (5961626002941558160043324555498827456301146197245447356101511789839902659216879053391129620199284980999602092404035589219498586936812841097518133553682708935371850284493724091 : Int) * 1099511627776 ≤ (4247050647995 : Int) * 1543395088490862710666743920135541598707218963544620537122492462462300320053409572901078164005335533356136307341663456288799964092267941998486544320561152000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1417665226765659809191046882737790018638744369977811848689196268187322190061266968280682607395912977501522118393076677572358461245959988640488822667767149847336732648364048384 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F04LogY) * q11EdgeS001G037082F04LogP6) / ((1 : Rat) - (q11EdgeS001G037082F04LogY ^ 2))))) + ((q11EdgeS001G037082F04LogUp - q11EdgeS001G037082F04LogDown) / q11EdgeS001G037082F04LogDown)) + ((q11EdgeS001G037082F04LogK : Rat) * L2.hi))) = N3.frac (4247050647995) 1099511627776 := root129_rup_cert (4247050647995 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G037082F04LogPositive.lo = N3.frac (4247050647925) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G037082F04LogPositive.hi = N3.frac (4247050647995) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247050647925 : Int) * 1099511627776 = (4247050647925 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082F04LogY) * q11EdgeS001G037082F04LogP6) / ((1 : Rat) - (q11EdgeS001G037082F04LogY ^ 2))))) + ((q11EdgeS001G037082F04LogK : Rat) * L2.lo))) = q11EdgeS001G037082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247050647995 : Int) * 1099511627776 = (4247050647995 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G037082F04LogY * q11EdgeS001G037082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082F04LogY) * q11EdgeS001G037082F04LogP6) / ((1 : Rat) - (q11EdgeS001G037082F04LogY ^ 2))))) + ((q11EdgeS001G037082F04LogUp - q11EdgeS001G037082F04LogDown) / q11EdgeS001G037082F04LogDown)) + ((q11EdgeS001G037082F04LogK : Rat) * L2.hi))) = q11EdgeS001G037082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G037082F04LogValue : QI := ⟨((4247050647925 : Rat) / 1099511627776), ((4247050647995 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082F04LogValue_exact : logI q11EdgeS001G037082F04LogArgument = q11EdgeS001G037082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082F04LogArgument q11EdgeS001G037082F04LogK q11EdgeS001G037082F04LogPositive q11EdgeS001G037082F04LogValue q11EdgeS001G037082F04LogK_exact q11EdgeS001G037082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F04LogArgument = N3.frac (292541287246693708634798554589999710754521) (6146825361834258508822600571388025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6146825361834258508822600571388025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6146825361834258508822600571388024999999 rfl
  have hInt7 : (0 : Int) * 6146825361834258508822600571388025000000 < (292541287246693708634798554589999710754521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292541287246693708634798554589999710754520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082F04LogPositive.lo = N3.frac (4247050647925) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G037082F04LogPositive.hi = N3.frac (4247050647995) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G037082F04LogValue.lo = N3.frac (4247050647925) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G037082F04LogValue.hi = N3.frac (4247050647995) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4247050647925 : Int) * 1099511627776 = (4247050647925 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G037082F04LogPositive.lo = q11EdgeS001G037082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4247050647995 : Int) * 1099511627776 = (4247050647995 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G037082F04LogPositive.hi = q11EdgeS001G037082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082F04AtanMagnitude : Rat := ((540766056342147711461 : Rat) / 10647044418750000000)
def q11EdgeS001G037082F04AtanReduced : Rat := ((10647044418750000000 : Rat) / 540766056342147711461)
def q11EdgeS001G037082F04AtanRatio : Rat := ((10647044418750000000 : Rat) / 540766056342147711461)
def q11EdgeS001G037082F04AtanDown : Rat := ((5412021059 : Rat) / 274877906944)
def q11EdgeS001G037082F04AtanUp : Rat := ((21648084237 : Rat) / 1099511627776)
def q11EdgeS001G037082F04AtanIndex : Nat := 0
theorem q11EdgeS001G037082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082F04AtanArgument = q11EdgeS001G037082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082F04AtanArgument = N3.frac (540766056342147711461) (10647044418750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (0 : Int) * 10647044418750000000 ≤ (540766056342147711461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540766056342147711461 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082F04AtanMagnitude = N3.frac (540766056342147711461) (10647044418750000000) := rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (540766056342147711461 : Int) * 10647044418750000000 = (540766056342147711461 : Int) * 10647044418750000000 := rfl
  have hBridge11 : q11EdgeS001G037082F04AtanArgument = q11EdgeS001G037082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082F04AtanMagnitude = q11EdgeS001G037082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G037082F04AtanMagnitude = N3.frac (540766056342147711461) (10647044418750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt5 : (1 : Int) * 10647044418750000000 < (540766056342147711461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530119011923397711460 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10647044418750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (540766056342147711461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (540766056342147711461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10647044418750000000 * (540766056342147711461 : Int) = (10647044418750000000 : Int) * 1 * (540766056342147711461 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082F04AtanMagnitude) = N3.frac (10647044418750000000) (540766056342147711461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082F04AtanReduced = N3.frac (10647044418750000000) (540766056342147711461) := rfl
  have hInt14 : (540766056342147711461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (540766056342147711461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10647044418750000000 : Int) * 540766056342147711461 = (10647044418750000000 : Int) * 540766056342147711461 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082F04AtanMagnitude) = q11EdgeS001G037082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082F04AtanIndex_exact : atIdx q11EdgeS001G037082F04AtanReduced = q11EdgeS001G037082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G037082F04AtanReduced = N3.frac (10647044418750000000) (540766056342147711461) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (540766056342147711461 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 540766056342147711460 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10647044418750000000 : Int) * 8 < (1 : Int) * 540766056342147711461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455589700992147711460 rfl
  have hBridge13 : q11EdgeS001G037082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082F04AtanIndex]
theorem q11EdgeS001G037082F04AtanRatio_exact : (q11EdgeS001G037082F04AtanReduced - (q11EdgeS001G037082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082F04AtanReduced * ((q11EdgeS001G037082F04AtanIndex : Rat) / 4)) = q11EdgeS001G037082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G037082F04AtanReduced = N3.frac (10647044418750000000) (540766056342147711461) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (540766056342147711461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (540766056342147711461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10647044418750000000 : Int) * 1 - (0 : Int) * 540766056342147711461) * (540766056342147711461 : Int) = (10647044418750000000 : Int) * 540766056342147711461 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082F04AtanReduced - ((q11EdgeS001G037082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (10647044418750000000) (540766056342147711461) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (540766056342147711461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10647044418750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 540766056342147711461 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082F04AtanReduced * ((q11EdgeS001G037082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082F04AtanReduced * ((q11EdgeS001G037082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (540766056342147711461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (540766056342147711461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10647044418750000000 : Int) * 1 * (540766056342147711461 : Int) = (10647044418750000000 : Int) * 540766056342147711461 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082F04AtanReduced - ((q11EdgeS001G037082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082F04AtanReduced * ((q11EdgeS001G037082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10647044418750000000) (540766056342147711461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082F04AtanRatio = N3.frac (10647044418750000000) (540766056342147711461) := rfl
  have hInt35 : (540766056342147711461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (540766056342147711461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10647044418750000000 : Int) * 540766056342147711461 = (10647044418750000000 : Int) * 540766056342147711461 := rfl
  have hBridge38 : ((q11EdgeS001G037082F04AtanReduced - ((q11EdgeS001G037082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082F04AtanReduced * ((q11EdgeS001G037082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082F04AtanDown_exact : rdn q11EdgeS001G037082F04AtanRatio = q11EdgeS001G037082F04AtanDown := by
  have hBridge1 : q11EdgeS001G037082F04AtanRatio = N3.frac (10647044418750000000) (540766056342147711461) := rfl
  have hInt2 : 0 < (540766056342147711461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (21648084236 : Int) * 540766056342147711461 ≤ (10647044418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 198852580337649371204 rfl
  have hInt4 : (10647044418750000000 : Int) * 1099511627776 < ((21648084236 : Int)+1) * 540766056342147711461 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 341913476004498340256 rfl
  have hBridge5 : (rdn q11EdgeS001G037082F04AtanRatio) = N3.frac (21648084236) 1099511627776 := root129_rdn_cert (21648084236 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21648084236 : Int) * 274877906944 = (5412021059 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082F04AtanRatio) = q11EdgeS001G037082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082F04AtanUp_exact : rup q11EdgeS001G037082F04AtanRatio = q11EdgeS001G037082F04AtanUp := by
  have hBridge1 : q11EdgeS001G037082F04AtanRatio = N3.frac (10647044418750000000) (540766056342147711461) := rfl
  have hInt2 : 0 < (540766056342147711461 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((21648084237 : Int)-1) * 540766056342147711461 < (10647044418750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 198852580337649371203 rfl
  have hInt4 : (10647044418750000000 : Int) * 1099511627776 ≤ (21648084237 : Int) * 540766056342147711461 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 341913476004498340257 rfl
  have hBridge5 : (rup q11EdgeS001G037082F04AtanRatio) = N3.frac (21648084237) 1099511627776 := root129_rup_cert (21648084237 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082F04AtanUp = N3.frac (21648084237) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21648084237 : Int) * 1099511627776 = (21648084237 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082F04AtanRatio) = q11EdgeS001G037082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082F04AtanH0 : Rat := ((8531894619142637909669421950075979692407395969656898929304809358652725692267584658142195801524956257193548061276517773 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G037082F04AtanH1 : Rat := ((37635671559689076970682973425268638822343698201143668595794483958429984556934566343568064295707 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G037082F04AtanH2 : Rat := ((298849141584789792175249355197285306059409912410832246382233042090711933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G037082F04AtanH3 : Rat := ((565019732605851932932730616219089031898368152815 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G037082F04AtanH4 : Rat := ((830872891237570022277167 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G037082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082F04AtanP1 : Rat := ((29289971943059481481 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G037082F04AtanP2 : Rat := ((857902456425211617068239713212581953361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G037082F04AtanP3 : Rat := ((25127938878576257650428110669116515584736724192842785207641 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G037082F04AtanP4 : Rat := ((735996624740412117385953658413406742381491841958634221491859137680778379196321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G037082F04AtanP5 : Rat := ((21557320488833148745742366110519351751600722596744023115845319249809790628013892582049079762831401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G037082F04AtanP6 : Rat := ((631413312285464232920206983732835898343630970918503695316777339827635289737127758857287558121656022808362483484784881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G037082F04AtanH6_exact : hsum (-q11EdgeS001G037082F04AtanDown ^ 2) 6 0 = q11EdgeS001G037082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5412021059 : Int) * (5412021059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (29289971943059481481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04AtanDown ^ 2) = (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) := pow_two q11EdgeS001G037082F04AtanDown
  have hBridge8 : (q11EdgeS001G037082F04AtanDown ^ 2) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F04AtanDown ^ 2)) = N3.frac (-29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082F04AtanH5_exact : hsum (-q11EdgeS001G037082F04AtanDown ^ 2) 5 1 = q11EdgeS001G037082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5412021059 : Int) * (5412021059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (29289971943059481481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04AtanDown ^ 2) = (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) := pow_two q11EdgeS001G037082F04AtanDown
  have hBridge8 : (q11EdgeS001G037082F04AtanDown ^ 2) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F04AtanDown ^ 2)) = N3.frac (-29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-29289971943059481481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH6)) = q11EdgeS001G037082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F04AtanDown ^ 2) 5 0 q11EdgeS001G037082F04AtanH6 q11EdgeS001G037082F04AtanH5 q11EdgeS001G037082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dbe38e0ffbe43b98 : q11EdgeS001G037082F04AtanH4 = N3.frac (830872891237570022277167) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F04AtanH4_exact : hsum (-q11EdgeS001G037082F04AtanDown ^ 2) 4 2 = q11EdgeS001G037082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5412021059 : Int) * (5412021059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (29289971943059481481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04AtanDown ^ 2) = (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) := pow_two q11EdgeS001G037082F04AtanDown
  have hBridge8 : (q11EdgeS001G037082F04AtanDown ^ 2) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F04AtanDown ^ 2)) = N3.frac (-29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F04AtanH4 = N3.frac (830872891237570022277167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dbe38e0ffbe43b98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-29289971943059481481 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-29289971943059481481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH5) = N3.frac (-29289971943059481481) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-29289971943059481481 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830872891237570022277167 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH5)) = N3.frac (830872891237570022277167) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830872891237570022277167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830872891237570022277167 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH5)) = q11EdgeS001G037082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F04AtanDown ^ 2) 4 1 q11EdgeS001G037082F04AtanH5 q11EdgeS001G037082F04AtanH4 q11EdgeS001G037082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_591dd237d5b16559 : q11EdgeS001G037082F04AtanH3 = N3.frac (565019732605851932932730616219089031898368152815) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F04AtanH3_exact : hsum (-q11EdgeS001G037082F04AtanDown ^ 2) 3 3 = q11EdgeS001G037082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5412021059 : Int) * (5412021059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (29289971943059481481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04AtanDown ^ 2) = (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) := pow_two q11EdgeS001G037082F04AtanDown
  have hBridge8 : (q11EdgeS001G037082F04AtanDown ^ 2) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F04AtanDown ^ 2)) = N3.frac (-29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F04AtanH3 = N3.frac (565019732605851932932730616219089031898368152815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_591dd237d5b16559
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F04AtanH4 = N3.frac (830872891237570022277167) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_dbe38e0ffbe43b98
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-29289971943059481481 : Int) * (830872891237570022277167 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-24336243672597138050089668987291729885644327 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH4) = N3.frac (-24336243672597138050089668987291729885644327) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-24336243672597138050089668987291729885644327 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565019732605851932932730616219089031898368152815 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH4)) = N3.frac (565019732605851932932730616219089031898368152815) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565019732605851932932730616219089031898368152815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565019732605851932932730616219089031898368152815 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH4)) = q11EdgeS001G037082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F04AtanDown ^ 2) 3 2 q11EdgeS001G037082F04AtanH4 q11EdgeS001G037082F04AtanH3 q11EdgeS001G037082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d0c243b98a0728a1 : q11EdgeS001G037082F04AtanH2 = N3.frac (298849141584789792175249355197285306059409912410832246382233042090711933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F04AtanH2_exact : hsum (-q11EdgeS001G037082F04AtanDown ^ 2) 2 4 = q11EdgeS001G037082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5412021059 : Int) * (5412021059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (29289971943059481481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04AtanDown ^ 2) = (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) := pow_two q11EdgeS001G037082F04AtanDown
  have hBridge8 : (q11EdgeS001G037082F04AtanDown ^ 2) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F04AtanDown ^ 2)) = N3.frac (-29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F04AtanH2 = N3.frac (298849141584789792175249355197285306059409912410832246382233042090711933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d0c243b98a0728a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F04AtanH3 = N3.frac (565019732605851932932730616219089031898368152815) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_591dd237d5b16559
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-29289971943059481481 : Int) * (565019732605851932932730616219089031898368152815 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-16549412115300373603701617517671769975748989259524257648757670519015 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH3) = N3.frac (-16549412115300373603701617517671769975748989259524257648757670519015) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-16549412115300373603701617517671769975748989259524257648757670519015 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298849141584789792175249355197285306059409912410832246382233042090711933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH3)) = N3.frac (298849141584789792175249355197285306059409912410832246382233042090711933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298849141584789792175249355197285306059409912410832246382233042090711933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298849141584789792175249355197285306059409912410832246382233042090711933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH3)) = q11EdgeS001G037082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F04AtanDown ^ 2) 2 3 q11EdgeS001G037082F04AtanH3 q11EdgeS001G037082F04AtanH2 q11EdgeS001G037082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5818c70d871b6600 : q11EdgeS001G037082F04AtanH1 = N3.frac (37635671559689076970682973425268638822343698201143668595794483958429984556934566343568064295707) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F04AtanH1_exact : hsum (-q11EdgeS001G037082F04AtanDown ^ 2) 1 5 = q11EdgeS001G037082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5412021059 : Int) * (5412021059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (29289971943059481481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04AtanDown ^ 2) = (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) := pow_two q11EdgeS001G037082F04AtanDown
  have hBridge8 : (q11EdgeS001G037082F04AtanDown ^ 2) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F04AtanDown ^ 2)) = N3.frac (-29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F04AtanH1 = N3.frac (37635671559689076970682973425268638822343698201143668595794483958429984556934566343568064295707) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5818c70d871b6600
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F04AtanH2 = N3.frac (298849141584789792175249355197285306059409912410832246382233042090711933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d0c243b98a0728a1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-29289971943059481481 : Int) * (298849141584789792175249355197285306059409912410832246382233042090711933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-8753282972225903557902896536669593887437713802833315961391545638981862691895986701119212773 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH2) = N3.frac (-8753282972225903557902896536669593887437713802833315961391545638981862691895986701119212773) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-8753282972225903557902896536669593887437713802833315961391545638981862691895986701119212773 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37635671559689076970682973425268638822343698201143668595794483958429984556934566343568064295707 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH2)) = N3.frac (37635671559689076970682973425268638822343698201143668595794483958429984556934566343568064295707) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37635671559689076970682973425268638822343698201143668595794483958429984556934566343568064295707 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37635671559689076970682973425268638822343698201143668595794483958429984556934566343568064295707 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH2)) = q11EdgeS001G037082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F04AtanDown ^ 2) 1 4 q11EdgeS001G037082F04AtanH2 q11EdgeS001G037082F04AtanH1 q11EdgeS001G037082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b98424d8e982f663 : q11EdgeS001G037082F04AtanH0 = N3.frac (8531894619142637909669421950075979692407395969656898929304809358652725692267584658142195801524956257193548061276517773) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F04AtanH0_exact : hsum (-q11EdgeS001G037082F04AtanDown ^ 2) 0 6 = q11EdgeS001G037082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (5412021059 : Int) * (5412021059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (29289971943059481481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082F04AtanDown ^ 2) = (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) := pow_two q11EdgeS001G037082F04AtanDown
  have hBridge8 : (q11EdgeS001G037082F04AtanDown ^ 2) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082F04AtanDown ^ 2)) = N3.frac (-29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082F04AtanH0 = N3.frac (8531894619142637909669421950075979692407395969656898929304809358652725692267584658142195801524956257193548061276517773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b98424d8e982f663
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082F04AtanH1 = N3.frac (37635671559689076970682973425268638822343698201143668595794483958429984556934566343568064295707) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_5818c70d871b6600
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-29289971943059481481 : Int) * (37635671559689076970682973425268638822343698201143668595794483958429984556934566343568064295707 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-1102347764041494739757671611371672255185066103274364722742931704238428872280014892206234298558286268637312874302067 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH1) = N3.frac (-1102347764041494739757671611371672255185066103274364722742931704238428872280014892206234298558286268637312874302067) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-1102347764041494739757671611371672255185066103274364722742931704238428872280014892206234298558286268637312874302067 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8531894619142637909669421950075979692407395969656898929304809358652725692267584658142195801524956257193548061276517773 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH1)) = N3.frac (8531894619142637909669421950075979692407395969656898929304809358652725692267584658142195801524956257193548061276517773) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8531894619142637909669421950075979692407395969656898929304809358652725692267584658142195801524956257193548061276517773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8531894619142637909669421950075979692407395969656898929304809358652725692267584658142195801524956257193548061276517773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082F04AtanDown ^ 2)) * q11EdgeS001G037082F04AtanH1)) = q11EdgeS001G037082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082F04AtanDown ^ 2) 0 5 q11EdgeS001G037082F04AtanH1 q11EdgeS001G037082F04AtanH0 q11EdgeS001G037082F04AtanH1_exact hBridge33
theorem q11EdgeS001G037082F04AtanP0_exact : (q11EdgeS001G037082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G037082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_429c4a7ca84a59a3 : q11EdgeS001G037082F04AtanP1 = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F04AtanP1_exact : (q11EdgeS001G037082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G037082F04AtanP1 = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_429c4a7ca84a59a3
  have hBridge2 : q11EdgeS001G037082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5412021059 : Int) * (5412021059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (29289971943059481481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F04AtanDown ^ 2) = (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) := pow_two q11EdgeS001G037082F04AtanDown
  have hBridge10 : (q11EdgeS001G037082F04AtanDown ^ 2) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (29289971943059481481 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (29289971943059481481 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F04AtanP0 * (q11EdgeS001G037082F04AtanDown ^ 2)) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29289971943059481481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (29289971943059481481 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F04AtanP0 * (q11EdgeS001G037082F04AtanDown ^ 2)) = q11EdgeS001G037082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F04AtanDown ^ 2) 0 q11EdgeS001G037082F04AtanP0 q11EdgeS001G037082F04AtanP1 q11EdgeS001G037082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_76ba383077b51004 : q11EdgeS001G037082F04AtanP2 = N3.frac (857902456425211617068239713212581953361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F04AtanP2_exact : (q11EdgeS001G037082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G037082F04AtanP2 = N3.frac (857902456425211617068239713212581953361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_76ba383077b51004
  have hBridge2 : q11EdgeS001G037082F04AtanP1 = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_429c4a7ca84a59a3
  have hBridge3 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5412021059 : Int) * (5412021059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (29289971943059481481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F04AtanDown ^ 2) = (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) := pow_two q11EdgeS001G037082F04AtanDown
  have hBridge10 : (q11EdgeS001G037082F04AtanDown ^ 2) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29289971943059481481 : Int) * (29289971943059481481 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (857902456425211617068239713212581953361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F04AtanP1 * (q11EdgeS001G037082F04AtanDown ^ 2)) = N3.frac (857902456425211617068239713212581953361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (857902456425211617068239713212581953361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (857902456425211617068239713212581953361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F04AtanP1 * (q11EdgeS001G037082F04AtanDown ^ 2)) = q11EdgeS001G037082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F04AtanDown ^ 2) 1 q11EdgeS001G037082F04AtanP1 q11EdgeS001G037082F04AtanP2 q11EdgeS001G037082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3d776a25dba8600b : q11EdgeS001G037082F04AtanP3 = N3.frac (25127938878576257650428110669116515584736724192842785207641) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F04AtanP3_exact : (q11EdgeS001G037082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G037082F04AtanP3 = N3.frac (25127938878576257650428110669116515584736724192842785207641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3d776a25dba8600b
  have hBridge2 : q11EdgeS001G037082F04AtanP2 = N3.frac (857902456425211617068239713212581953361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_76ba383077b51004
  have hBridge3 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5412021059 : Int) * (5412021059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (29289971943059481481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F04AtanDown ^ 2) = (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) := pow_two q11EdgeS001G037082F04AtanDown
  have hBridge10 : (q11EdgeS001G037082F04AtanDown ^ 2) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (857902456425211617068239713212581953361 : Int) * (29289971943059481481 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (25127938878576257650428110669116515584736724192842785207641 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F04AtanP2 * (q11EdgeS001G037082F04AtanDown ^ 2)) = N3.frac (25127938878576257650428110669116515584736724192842785207641) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25127938878576257650428110669116515584736724192842785207641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (25127938878576257650428110669116515584736724192842785207641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F04AtanP2 * (q11EdgeS001G037082F04AtanDown ^ 2)) = q11EdgeS001G037082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F04AtanDown ^ 2) 2 q11EdgeS001G037082F04AtanP2 q11EdgeS001G037082F04AtanP3 q11EdgeS001G037082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0ad8abec85f63f61 : q11EdgeS001G037082F04AtanP4 = N3.frac (735996624740412117385953658413406742381491841958634221491859137680778379196321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F04AtanP4_exact : (q11EdgeS001G037082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G037082F04AtanP4 = N3.frac (735996624740412117385953658413406742381491841958634221491859137680778379196321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0ad8abec85f63f61
  have hBridge2 : q11EdgeS001G037082F04AtanP3 = N3.frac (25127938878576257650428110669116515584736724192842785207641) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_3d776a25dba8600b
  have hBridge3 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5412021059 : Int) * (5412021059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (29289971943059481481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F04AtanDown ^ 2) = (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) := pow_two q11EdgeS001G037082F04AtanDown
  have hBridge10 : (q11EdgeS001G037082F04AtanDown ^ 2) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25127938878576257650428110669116515584736724192842785207641 : Int) * (29289971943059481481 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (735996624740412117385953658413406742381491841958634221491859137680778379196321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F04AtanP3 * (q11EdgeS001G037082F04AtanDown ^ 2)) = N3.frac (735996624740412117385953658413406742381491841958634221491859137680778379196321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (735996624740412117385953658413406742381491841958634221491859137680778379196321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (735996624740412117385953658413406742381491841958634221491859137680778379196321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F04AtanP3 * (q11EdgeS001G037082F04AtanDown ^ 2)) = q11EdgeS001G037082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F04AtanDown ^ 2) 3 q11EdgeS001G037082F04AtanP3 q11EdgeS001G037082F04AtanP4 q11EdgeS001G037082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5853f25a52b15d12 : q11EdgeS001G037082F04AtanP5 = N3.frac (21557320488833148745742366110519351751600722596744023115845319249809790628013892582049079762831401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F04AtanP5_exact : (q11EdgeS001G037082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G037082F04AtanP5 = N3.frac (21557320488833148745742366110519351751600722596744023115845319249809790628013892582049079762831401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5853f25a52b15d12
  have hBridge2 : q11EdgeS001G037082F04AtanP4 = N3.frac (735996624740412117385953658413406742381491841958634221491859137680778379196321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0ad8abec85f63f61
  have hBridge3 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5412021059 : Int) * (5412021059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (29289971943059481481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F04AtanDown ^ 2) = (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) := pow_two q11EdgeS001G037082F04AtanDown
  have hBridge10 : (q11EdgeS001G037082F04AtanDown ^ 2) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (735996624740412117385953658413406742381491841958634221491859137680778379196321 : Int) * (29289971943059481481 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (21557320488833148745742366110519351751600722596744023115845319249809790628013892582049079762831401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F04AtanP4 * (q11EdgeS001G037082F04AtanDown ^ 2)) = N3.frac (21557320488833148745742366110519351751600722596744023115845319249809790628013892582049079762831401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21557320488833148745742366110519351751600722596744023115845319249809790628013892582049079762831401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (21557320488833148745742366110519351751600722596744023115845319249809790628013892582049079762831401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F04AtanP4 * (q11EdgeS001G037082F04AtanDown ^ 2)) = q11EdgeS001G037082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F04AtanDown ^ 2) 4 q11EdgeS001G037082F04AtanP4 q11EdgeS001G037082F04AtanP5 q11EdgeS001G037082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_05834855719cc651 : q11EdgeS001G037082F04AtanP6 = N3.frac (631413312285464232920206983732835898343630970918503695316777339827635289737127758857287558121656022808362483484784881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F04AtanP6_exact : (q11EdgeS001G037082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G037082F04AtanP6 = N3.frac (631413312285464232920206983732835898343630970918503695316777339827635289737127758857287558121656022808362483484784881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_05834855719cc651
  have hBridge2 : q11EdgeS001G037082F04AtanP5 = N3.frac (21557320488833148745742366110519351751600722596744023115845319249809790628013892582049079762831401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5853f25a52b15d12
  have hBridge3 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (5412021059 : Int) * (5412021059 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (29289971943059481481 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082F04AtanDown ^ 2) = (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanDown) := pow_two q11EdgeS001G037082F04AtanDown
  have hBridge10 : (q11EdgeS001G037082F04AtanDown ^ 2) = N3.frac (29289971943059481481) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21557320488833148745742366110519351751600722596744023115845319249809790628013892582049079762831401 : Int) * (29289971943059481481 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (631413312285464232920206983732835898343630970918503695316777339827635289737127758857287558121656022808362483484784881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082F04AtanP5 * (q11EdgeS001G037082F04AtanDown ^ 2)) = N3.frac (631413312285464232920206983732835898343630970918503695316777339827635289737127758857287558121656022808362483484784881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (631413312285464232920206983732835898343630970918503695316777339827635289737127758857287558121656022808362483484784881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (631413312285464232920206983732835898343630970918503695316777339827635289737127758857287558121656022808362483484784881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082F04AtanP5 * (q11EdgeS001G037082F04AtanDown ^ 2)) = q11EdgeS001G037082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082F04AtanDown ^ 2) 5 q11EdgeS001G037082F04AtanP5 q11EdgeS001G037082F04AtanP6 q11EdgeS001G037082F04AtanP5_exact hBridge19
def q11EdgeS001G037082F04AtanSeries : QI := ⟨((45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941 : Rat) / (45045 * 2 ^ 494)), ((45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G037082F04AtanShifted : QI := ⟨((45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941 : Rat) / (45045 * 2 ^ 494)), ((45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G037082F04AtanPositive : QI := ⟨((68161186870856728407870368631921247191832454798391843676646686475713732270135888236846894572342004565201597410796865657530658369548451960221456358658731346557989477313 : Rat) / (859165191650390625 * 2 ^ 494)), ((68161186870896694778129472834417179481994327144657344473601394075910326540584465033822310237083064919685594923288736549550093031519613023702790577688642816270972822591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G037082F04AtanValue : QI := ⟨((1705463538581 : Rat) / 1099511627776), ((1705463538583 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_86c1ffb87af75f0e : q11EdgeS001G037082F04AtanSeries.lo = N3.frac (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a515992ddea015bf : q11EdgeS001G037082F04AtanSeries.hi = N3.frac (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F04AtanSeries_exact : atser q11EdgeS001G037082F04AtanRatio = q11EdgeS001G037082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082F04AtanRatio q11EdgeS001G037082F04AtanDown q11EdgeS001G037082F04AtanUp q11EdgeS001G037082F04AtanH0 q11EdgeS001G037082F04AtanP6 q11EdgeS001G037082F04AtanSeries
    q11EdgeS001G037082F04AtanDown_exact q11EdgeS001G037082F04AtanUp_exact q11EdgeS001G037082F04AtanH0_exact q11EdgeS001G037082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F04AtanDown = N3.frac (5412021059) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G037082F04AtanUp = N3.frac (21648084237) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G037082F04AtanH0 = N3.frac (8531894619142637909669421950075979692407395969656898929304809358652725692267584658142195801524956257193548061276517773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b98424d8e982f663
  have hBridge7 : q11EdgeS001G037082F04AtanP6 = N3.frac (631413312285464232920206983732835898343630970918503695316777339827635289737127758857287558121656022808362483484784881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_05834855719cc651
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (5412021059 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5412021059 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (5412021059 : Int) * (8531894619142637909669421950075979692407395969656898929304809358652725692267584658142195801524956257193548061276517773 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (46174793351968740891942651322168048745365169395134862010032180479008835314302521632930879494354447577985302346557136609663781607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanH0) = N3.frac (46174793351968740891942651322168048745365169395134862010032180479008835314302521632930879494354447577985302346557136609663781607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (5412021059 : Int) * (631413312285464232920206983732835898343630970918503695316777339827635289737127758857287558121656022808362483484784881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (3417222143021875848155441262600978311626914033135558571823718639161161618228902005109114040173088879393042081925195482056808979 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanP6) = N3.frac (3417222143021875848155441262600978311626914033135558571823718639161161618228902005109114040173088879393042081925195482056808979) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3417222143021875848155441262600978311626914033135558571823718639161161618228902005109114040173088879393042081925195482056808979 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (3417222143021875848155441262600978311626914033135558571823718639161161618228902005109114040173088879393042081925195482056808979 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanP6) / (13 : Rat)) = N3.frac (3417222143021875848155441262600978311626914033135558571823718639161161618228902005109114040173088879393042081925195482056808979) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((46174793351968740891942651322168048745365169395134862010032180479008835314302521632930879494354447577985302346557136609663781607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (3417222143021875848155441262600978311626914033135558571823718639161161618228902005109114040173088879393042081925195482056808979 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanH0) - ((q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanP6) / (13 : Rat))) = N3.frac (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((46174793351968740891942651322168048745365169395134862010032180479008835314302521632930879494354447577985302346557136609663781607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (3417222143021875848155441262600978311626914033135558571823718639161161618228902005109114040173088879393042081925195482056808979 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (45355293667584014136225045982068989504794300530939805309893937155072001431445294637179860568504300065470049023094024757766660751160233542958172615322411 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanH0) + ((q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanP6) / (13 : Rat))) = N3.frac (45355293667584014136225045982068989504794300530939805309893937155072001431445294637179860568504300065470049023094024757766660751160233542958172615322411) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((21648084237 : Int) * 274877906944 - (5412021059 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G037082F04AtanUp - q11EdgeS001G037082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((45355293667584014136225045982068989504794300530939805309893937155072001431445294637179860568504300065470049023094024757766660751160233542958172615322411 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanH0) + ((q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G037082F04AtanUp - q11EdgeS001G037082F04AtanDown)) = N3.frac (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082F04AtanSeries.lo = N3.frac (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86c1ffb87af75f0e
  have hBridge52 : q11EdgeS001G037082F04AtanSeries.hi = N3.frac (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a515992ddea015bf
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanH0) - ((q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanP6) / (13 : Rat))) = q11EdgeS001G037082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanH0) + ((q11EdgeS001G037082F04AtanDown * q11EdgeS001G037082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G037082F04AtanUp - q11EdgeS001G037082F04AtanDown)) = q11EdgeS001G037082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b95e4737ed02263d : q11EdgeS001G037082F04AtanShifted.lo = N3.frac (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_42769044651aa82c : q11EdgeS001G037082F04AtanShifted.hi = N3.frac (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F04AtanShifted_exact : atanS q11EdgeS001G037082F04AtanReduced = q11EdgeS001G037082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082F04AtanReduced q11EdgeS001G037082F04AtanRatio q11EdgeS001G037082F04AtanIndex q11EdgeS001G037082F04AtanSeries q11EdgeS001G037082F04AtanShifted
    q11EdgeS001G037082F04AtanIndex_exact q11EdgeS001G037082F04AtanRatio_exact q11EdgeS001G037082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F04AtanSeries.lo = N3.frac (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_86c1ffb87af75f0e
  have hBridge5 : q11EdgeS001G037082F04AtanSeries.hi = N3.frac (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a515992ddea015bf
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082F04AtanSeries.lo) = N3.frac (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082F04AtanSeries.hi) = N3.frac (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082F04AtanShifted.lo = N3.frac (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b95e4737ed02263d
  have hBridge17 : q11EdgeS001G037082F04AtanShifted.hi = N3.frac (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_42769044651aa82c
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082F04AtanSeries.lo) = q11EdgeS001G037082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082F04AtanSeries.hi) = q11EdgeS001G037082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_337d28dbafe25057 : q11EdgeS001G037082F04AtanPositive.lo = N3.frac (68161186870856728407870368631921247191832454798391843676646686475713732270135888236846894572342004565201597410796865657530658369548451960221456358658731346557989477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1fd4b56428dbd9cc : q11EdgeS001G037082F04AtanPositive.hi = N3.frac (68161186870896694778129472834417179481994327144657344473601394075910326540584465033822310237083064919685594923288736549550093031519613023702790577688642816270972822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082F04AtanPositive_exact : atanP q11EdgeS001G037082F04AtanMagnitude = q11EdgeS001G037082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082F04AtanMagnitude q11EdgeS001G037082F04AtanReduced q11EdgeS001G037082F04AtanShifted q11EdgeS001G037082F04AtanPositive
    q11EdgeS001G037082F04AtanReduced_exact q11EdgeS001G037082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F04AtanMagnitude = N3.frac (540766056342147711461) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (1 : Int) * 10647044418750000000 < (540766056342147711461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 530119011923397711460 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082F04AtanShifted.lo = N3.frac (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b95e4737ed02263d
  have hBridge24 : q11EdgeS001G037082F04AtanShifted.hi = N3.frac (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_42769044651aa82c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (45355293669679402957722365174695824124078471042937230915792192644696303896859176028096213173702909721751743730977835816054933390201261775301273234811691 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68161186870856728407870368631921247191832454798391843676646686475713732270135888236846894572342004565201597410796865657530658369548451960221456358658731346557989477313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082F04AtanShifted.hi) = N3.frac (68161186870856728407870368631921247191832454798391843676646686475713732270135888236846894572342004565201597410796865657530658369548451960221456358658731346557989477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (45355293667584014136201364632617847905166583322989980530194362640822372010542556267010473718489973774574642862795625251832466969532491938267518929097941 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68161186870896694778129472834417179481994327144657344473601394075910326540584465033822310237083064919685594923288736549550093031519613023702790577688642816270972822591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082F04AtanShifted.lo) = N3.frac (68161186870896694778129472834417179481994327144657344473601394075910326540584465033822310237083064919685594923288736549550093031519613023702790577688642816270972822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082F04AtanPositive.lo = N3.frac (68161186870856728407870368631921247191832454798391843676646686475713732270135888236846894572342004565201597410796865657530658369548451960221456358658731346557989477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_337d28dbafe25057
  have hBridge46 : q11EdgeS001G037082F04AtanPositive.hi = N3.frac (68161186870896694778129472834417179481994327144657344473601394075910326540584465033822310237083064919685594923288736549550093031519613023702790577688642816270972822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1fd4b56428dbd9cc
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68161186870856728407870368631921247191832454798391843676646686475713732270135888236846894572342004565201597410796865657530658369548451960221456358658731346557989477313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68161186870856728407870368631921247191832454798391843676646686475713732270135888236846894572342004565201597410796865657530658369548451960221456358658731346557989477313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082F04AtanShifted.hi) = q11EdgeS001G037082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68161186870896694778129472834417179481994327144657344473601394075910326540584465033822310237083064919685594923288736549550093031519613023702790577688642816270972822591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68161186870896694778129472834417179481994327144657344473601394075910326540584465033822310237083064919685594923288736549550093031519613023702790577688642816270972822591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082F04AtanShifted.lo) = q11EdgeS001G037082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082F04AtanValue_exact : atanI q11EdgeS001G037082F04AtanArgument = q11EdgeS001G037082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082F04AtanArgument q11EdgeS001G037082F04AtanMagnitude q11EdgeS001G037082F04AtanPositive q11EdgeS001G037082F04AtanValue
    q11EdgeS001G037082F04AtanMagnitude_exact q11EdgeS001G037082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F04AtanArgument = N3.frac (540766056342147711461) (10647044418750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10647044418750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10647044418749999999 rfl
  have hInt7 : (0 : Int) * 10647044418750000000 ≤ (540766056342147711461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540766056342147711461 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082F04AtanPositive.lo = N3.frac (68161186870856728407870368631921247191832454798391843676646686475713732270135888236846894572342004565201597410796865657530658369548451960221456358658731346557989477313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_337d28dbafe25057
  have hBridge10 : q11EdgeS001G037082F04AtanPositive.hi = N3.frac (68161186870896694778129472834417179481994327144657344473601394075910326540584465033822310237083064919685594923288736549550093031519613023702790577688642816270972822591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1fd4b56428dbd9cc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1705463538581 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68161186870856728407870368631921247191832454798391843676646686475713732270135888236846894572342004565201597410796865657530658369548451960221456358658731346557989477313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 18536501879958897275799909027365109081351994520679124394041205576886501025976637474614490011553961792782864116309912773859742560561593653609659575451384978296052645888 rfl
  have hInt13 : (68161186870856728407870368631921247191832454798391843676646686475713732270135888236846894572342004565201597410796865657530658369548451960221456358658731346557989477313 : Int) * 1099511627776 < ((1705463538581 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25406986697848562118757605727645258494412256521928258571724646062590020841253469512360256367350724407496637168803762641241961834586387850022165730148615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G037082F04AtanPositive.lo) = N3.frac (1705463538581) 1099511627776 := root129_rdn_cert (1705463538581 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1705463538583 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68161186870896694778129472834417179481994327144657344473601394075910326540584465033822310237083064919685594923288736549550093031519613023702790577688642816270972822591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 18536502122037414451147228646914555479888839409567558666551337849759826903730081481292103535608961095975221283117970369945663842446668707845509967146226466087675887615 rfl
  have hInt17 : (68161186870896694778129472834417179481994327144657344473601394075910326540584465033822310237083064919685594923288736549550093031519613023702790577688642816270972822591 : Int) * 1099511627776 ≤ (1705463538583 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25406986455770044943410286108095812095875411633039824299214513789716694963500025505682642843295725104304280001995705045156040552701312795786315338453773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G037082F04AtanPositive.hi) = N3.frac (1705463538583) 1099511627776 := root129_rup_cert (1705463538583 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082F04AtanValue.lo = N3.frac (1705463538581) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G037082F04AtanValue.hi = N3.frac (1705463538583) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1705463538581 : Int) * 1099511627776 = (1705463538581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082F04AtanPositive.lo) = q11EdgeS001G037082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1705463538583 : Int) * 1099511627776 = (1705463538583 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082F04AtanPositive.hi) = q11EdgeS001G037082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082F04 : EV := ⟨⟨((1823653218141 : Rat) / 274877906944), ((7294612872807 : Rat) / 1099511627776)⟩, ⟨((4247050647925 : Rat) / 2199023255552), ((4247050647995 : Rat) / 2199023255552)⟩, ⟨((1705463538581 : Rat) / 1099511627776), ((1705463538583 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G037082F04AtU_exact : edge q11EdgeS001G037082F04U q11EdgeS001G037082Y = q11EdgeS001G037082F04 := by
  refine q11Edge082_exact q11EdgeS001G037082F04U q11EdgeS001G037082Y q11EdgeS001G037082F04LogArgument q11EdgeS001G037082F04AtanArgument q11EdgeS001G037082F04LogValue q11EdgeS001G037082F04AtanValue q11EdgeS001G037082F04
    q11EdgeS001G037082F04LogArgument_exact q11EdgeS001G037082F04AtanArgument_exact q11EdgeS001G037082F04LogValue_exact q11EdgeS001G037082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082F04U = N3.frac (540766056342147711461) (78401692340371445000) := rfl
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
  have hInt18 : (0 : Int) * 78401692340371445000 ≤ (540766056342147711461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 540766056342147711461 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082F04LogValue.lo = N3.frac (4247050647925) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G037082F04LogValue.hi = N3.frac (4247050647995) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4247050647925 : Int) * (2199023255552 : Int) = (4247050647925 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F04LogValue.lo) = N3.frac (4247050647925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4247050647995 : Int) * (2199023255552 : Int) = (4247050647995 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F04LogValue.hi) = N3.frac (4247050647995) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082F04AtanValue.lo = N3.frac (1705463538581) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G037082F04AtanValue.hi = N3.frac (1705463538583) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4247050647925 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048027392373 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F04LogValue.lo) - (1 : Rat)) = N3.frac (2048027392373) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (540766056342147711461 : Int) * (2048027392373 : Int) * (172407144731109917064838512640000 : Int) = (1107503696254239576197861436086953 : Int) * 78401692340371445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F04LogValue.lo) - (1 : Rat))) = N3.frac (1107503696254239576197861436086953) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (1705463538581 : Int) * (1077544654569436981655240704 : Int) = (226976825622880766809921875 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082F04AtanValue.lo) = N3.frac (226976825622880766809921875) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1107503696254239576197861436086953 : Int) * 1077544654569436981655240704 + (226976825622880766809921875 : Int) * 172407144731109917064838512640000) * (172407144731109917064838512640000 : Int) = (1143819988353900498887448936086953 : Int) * 172407144731109917064838512640000 * 1077544654569436981655240704 := rfl
  have hBridge57 : ((q11EdgeS001G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F04AtanValue.lo)) = N3.frac (1143819988353900498887448936086953) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4247050647995 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048027392443 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F04LogValue.hi) - (1 : Rat)) = N3.frac (2048027392443) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (540766056342147711461 : Int) * (2048027392443 : Int) * (172407144731109917064838512640000 : Int) = (1107503696292093200141811775889223 : Int) * 78401692340371445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F04LogValue.hi) - (1 : Rat))) = N3.frac (1107503696292093200141811775889223) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (1705463538583 : Int) * (1077544654569436981655240704 : Int) = (226976825623146942920390625 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082F04AtanValue.hi) = N3.frac (226976825623146942920390625) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (172407144731109917064838512640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((1107503696292093200141811775889223 : Int) * 1077544654569436981655240704 + (226976825623146942920390625 : Int) * 172407144731109917064838512640000) * (172407144731109917064838512640000 : Int) = (1143819988391796711009074275889223 : Int) * 172407144731109917064838512640000 * 1077544654569436981655240704 := rfl
  have hBridge77 : ((q11EdgeS001G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F04AtanValue.hi)) = N3.frac (1143819988391796711009074275889223) (172407144731109917064838512640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172407144731109917064838512640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7294612872564 : Int) * 172407144731109917064838512640000 ≤ (1143819988353900498887448936086953 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 163490794107990603397457697046528 rfl
  have hInt80 : (1143819988353900498887448936086953 : Int) * 1099511627776 < ((7294612872564 : Int)+1) * 172407144731109917064838512640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8916350623119313667380815593471 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F04AtanValue.lo))) = N3.frac (7294612872564) 1099511627776 := root129_rdn_cert (7294612872564 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (172407144731109917064838512640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7294612872807 : Int)-1) * 172407144731109917064838512640000 < (1143819988391796711009074275889223 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 108287645572250530509547318018047 rfl
  have hInt84 : (1143819988391796711009074275889223 : Int) * 1099511627776 ≤ (7294612872807 : Int) * 172407144731109917064838512640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64119499158859386555291194621952 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F04AtanValue.hi))) = N3.frac (7294612872807) 1099511627776 := root129_rup_cert (7294612872807 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082F04.g.lo = N3.frac (1823653218141) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7294612872564 : Int) * 274877906944 = (1823653218141 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F04AtanValue.lo))) = q11EdgeS001G037082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082F04.g.hi = N3.frac (7294612872807) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7294612872807 : Int) * 1099511627776 = (7294612872807 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082F04AtanValue.hi))) = q11EdgeS001G037082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082F04.l.lo = N3.frac (4247050647925) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4247050647925 : Int) * 2199023255552 = (4247050647925 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F04LogValue.lo) = q11EdgeS001G037082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082F04.l.hi = N3.frac (4247050647995) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4247050647995 : Int) * 2199023255552 = (4247050647995 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082F04LogValue.hi) = q11EdgeS001G037082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082F04.a.lo = N3.frac (1705463538581) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1705463538581 : Int) * 1099511627776 = (1705463538581 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G037082F04AtanValue.lo = q11EdgeS001G037082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082F04.a.hi = N3.frac (1705463538583) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1705463538583 : Int) * 1099511627776 = (1705463538583 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G037082F04AtanValue.hi = q11EdgeS001G037082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082F04_exact : edge (q11EdgeS001G037082X + frequencyEdge 4) q11EdgeS001G037082Y = q11EdgeS001G037082F04 := by
  rw [q11EdgeS001G037082F04U_exact]
  exact q11EdgeS001G037082F04AtU_exact

end Li2Lean.P0.Q11Data
end
