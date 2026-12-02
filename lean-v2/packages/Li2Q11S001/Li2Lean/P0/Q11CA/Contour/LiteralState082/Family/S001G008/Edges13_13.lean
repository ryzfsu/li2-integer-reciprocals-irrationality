/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G008.Coordinates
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
def q11EdgeS001G008082F04U : Rat := ((8640530839685047045549 : Rat) / 1251731307114131005000)
def q11EdgeS001G008082F04LogArgument : Rat := ((74670122126094902172083858825837413680711401 : Rat) / 1566831265209650953128772956302310025000000)
def q11EdgeS001G008082F04AtanArgument : Rat := ((8640530839685047045549 : Rat) / 106531378225000000000)
theorem q11EdgeS001G008082F04U_exact : q11EdgeS001G008082X + frequencyEdge 4 = q11EdgeS001G008082F04U := by
  have hBridge1 : q11EdgeS001G008082X = N3.frac (3007739957671457523049) (1251731307114131005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007739957671457523049 : Int) * 2 + (9 : Int) * 1251731307114131005000) * (1251731307114131005000 : Int) = (8640530839685047045549 : Int) * 1251731307114131005000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G008082X + frequencyEdge 4) = N3.frac (8640530839685047045549) (1251731307114131005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G008082F04U = N3.frac (8640530839685047045549) (1251731307114131005000) := rfl
  have hInt9 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8640530839685047045549 : Int) * 1251731307114131005000 = (8640530839685047045549 : Int) * 1251731307114131005000 := rfl
  have hBridge12 : (q11EdgeS001G008082X + frequencyEdge 4) = q11EdgeS001G008082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G008082F04LogArgument_exact : q11EdgeS001G008082F04U ^ 2 + q11EdgeS001G008082Y ^ 2 = q11EdgeS001G008082F04LogArgument := by
  have hBridge1 : q11EdgeS001G008082F04U = N3.frac (8640530839685047045549) (1251731307114131005000) := rfl
  have hInt2 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8640530839685047045549 : Int) * (8640530839685047045549 : Int) * (1566831265209650953128772956302310025000000 : Int) = (74658773191548384167933233825837413680711401 : Int) * 1251731307114131005000 * 1251731307114131005000 := rfl
  have hBridge6 : (q11EdgeS001G008082F04U * q11EdgeS001G008082F04U) = N3.frac (74658773191548384167933233825837413680711401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04U ^ 2) = (q11EdgeS001G008082F04U * q11EdgeS001G008082F04U) := pow_two q11EdgeS001G008082F04U
  have hBridge8 : (q11EdgeS001G008082F04U ^ 2) = N3.frac (74658773191548384167933233825837413680711401) (1566831265209650953128772956302310025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt10 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62673250608386038125150918252092401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21306275645000000 : Int) * (21306275645000000 : Int) * (62673250608386038125150918252092401 : Int) = (453957381860720166025000000000000 : Int) * 250346261422826201 * 250346261422826201 := rfl
  have hBridge14 : (q11EdgeS001G008082Y * q11EdgeS001G008082Y) = N3.frac (453957381860720166025000000000000) (62673250608386038125150918252092401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G008082Y ^ 2) = (q11EdgeS001G008082Y * q11EdgeS001G008082Y) := pow_two q11EdgeS001G008082Y
  have hBridge16 : (q11EdgeS001G008082Y ^ 2) = N3.frac (453957381860720166025000000000000) (62673250608386038125150918252092401) := hBridge15.trans hBridge14
  have hInt17 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62673250608386038125150918252092401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((74658773191548384167933233825837413680711401 : Int) * 62673250608386038125150918252092401 + (453957381860720166025000000000000 : Int) * 1566831265209650953128772956302310025000000) * (1566831265209650953128772956302310025000000 : Int) = (74670122126094902172083858825837413680711401 : Int) * 1566831265209650953128772956302310025000000 * 62673250608386038125150918252092401 := rfl
  have hBridge21 : ((q11EdgeS001G008082F04U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = N3.frac (74670122126094902172083858825837413680711401) (1566831265209650953128772956302310025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G008082F04LogArgument = N3.frac (74670122126094902172083858825837413680711401) (1566831265209650953128772956302310025000000) := rfl
  have hInt23 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74670122126094902172083858825837413680711401 : Int) * 1566831265209650953128772956302310025000000 = (74670122126094902172083858825837413680711401 : Int) * 1566831265209650953128772956302310025000000 := rfl
  have hBridge26 : ((q11EdgeS001G008082F04U ^ 2) + (q11EdgeS001G008082Y ^ 2)) = q11EdgeS001G008082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G008082F04AtanArgument_exact : q11EdgeS001G008082F04U / q11EdgeS001G008082Y = q11EdgeS001G008082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G008082F04U = N3.frac (8640530839685047045549) (1251731307114131005000) := rfl
  have hBridge2 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
  have hInt3 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (21306275645000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8640530839685047045549 : Int) * 250346261422826201 * (106531378225000000000 : Int) = (8640530839685047045549 : Int) * 1251731307114131005000 * (21306275645000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G008082F04U / q11EdgeS001G008082Y) = N3.frac (8640530839685047045549) (106531378225000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G008082F04AtanArgument = N3.frac (8640530839685047045549) (106531378225000000000) := rfl
  have hInt10 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8640530839685047045549 : Int) * 106531378225000000000 = (8640530839685047045549 : Int) * 106531378225000000000 := rfl
  have hBridge13 : (q11EdgeS001G008082F04U / q11EdgeS001G008082Y) = q11EdgeS001G008082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G008082F04LogK : Int := 6
def q11EdgeS001G008082F04LogDown : Rat := ((409368563981 : Rat) / 549755813888)
def q11EdgeS001G008082F04LogUp : Rat := ((818737127963 : Rat) / 1099511627776)
def q11EdgeS001G008082F04LogY : Rat := ((-140387249907 : Rat) / 959124377869)
theorem q11EdgeS001G008082F04LogK_exact : logRed q11EdgeS001G008082F04LogArgument = q11EdgeS001G008082F04LogK := by
  have hBridge1 : q11EdgeS001G008082F04LogArgument = N3.frac (74670122126094902172083858825837413680711401) (1566831265209650953128772956302310025000000) := rfl
  have hInt2 : (1566831265209650953128772956302310025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (782998846593019374424890340987598790248601 : Int) * 74670122126094902172083858825837413680711401 + (-37315198386642506199110511221559685204560533 : Int) * 1566831265209650953128772956302310025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G008082F04LogArgument.num = (74670122126094902172083858825837413680711401 : Int) ∧ q11EdgeS001G008082F04LogArgument.den = (1566831265209650953128772956302310025000000 : Nat) := N3.canonical hInt2 (782998846593019374424890340987598790248601) (-37315198386642506199110511221559685204560533) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74670122126094902172083858825837413680711401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74670122126094902172083858825837413680711401 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74670122126094902172083858825837413680711401 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1566831265209650953128772956302310025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1566831265209650953128772956302310025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1566831265209650953128772956302310025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50138600486708830500120734601673920800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74670122126094902172083858825837413680711401 : Int) * 1 * (50138600486708830500120734601673920800000000 : Int) = (74670122126094902172083858825837413680711401 : Int) * 1566831265209650953128772956302310025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G008082F04LogArgument / pow2z (5 : Int)) = N3.frac (74670122126094902172083858825837413680711401) (50138600486708830500120734601673920800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50138600486708830500120734601673920800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50138600486708830500120734601673920799999999 rfl
  have hInt41 : (4 : Int) * 50138600486708830500120734601673920800000000 < (74670122126094902172083858825837413680711401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23455964431449384515768638070816557842134202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G008082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G008082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G008082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74670122126094902172083858825837413680711401 : Int) - (Nat.log2 1566831265209650953128772956302310025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G008082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G008082F04LogDown_exact : rdn (q11EdgeS001G008082F04LogArgument / pow2z q11EdgeS001G008082F04LogK) = q11EdgeS001G008082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G008082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G008082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F04LogArgument = N3.frac (74670122126094902172083858825837413680711401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100277200973417661000241469203347841600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74670122126094902172083858825837413680711401 : Int) * 1 * (100277200973417661000241469203347841600000000 : Int) = (74670122126094902172083858825837413680711401 : Int) * 1566831265209650953128772956302310025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F04LogArgument / pow2z q11EdgeS001G008082F04LogK) = N3.frac (74670122126094902172083858825837413680711401) (100277200973417661000241469203347841600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100277200973417661000241469203347841600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818737127962 : Int) * 100277200973417661000241469203347841600000000 ≤ (74670122126094902172083858825837413680711401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51073338657964999531594815545177227991474176 rfl
  have hInt18 : (74670122126094902172083858825837413680711401 : Int) * 1099511627776 < ((818737127962 : Int)+1) * 100277200973417661000241469203347841600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49203862315452661468646653658170613608525823 rfl
  have hBridge19 : (rdn (q11EdgeS001G008082F04LogArgument / pow2z q11EdgeS001G008082F04LogK)) = N3.frac (818737127962) 1099511627776 := root129_rdn_cert (818737127962 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082F04LogDown = N3.frac (409368563981) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818737127962 : Int) * 549755813888 = (409368563981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G008082F04LogArgument / pow2z q11EdgeS001G008082F04LogK)) = q11EdgeS001G008082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082F04LogUp_exact : rup (q11EdgeS001G008082F04LogArgument / pow2z q11EdgeS001G008082F04LogK) = q11EdgeS001G008082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G008082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G008082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G008082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F04LogArgument = N3.frac (74670122126094902172083858825837413680711401) (1566831265209650953128772956302310025000000) := rfl
  have hInt10 : (1566831265209650953128772956302310025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100277200973417661000241469203347841600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74670122126094902172083858825837413680711401 : Int) * 1 * (100277200973417661000241469203347841600000000 : Int) = (74670122126094902172083858825837413680711401 : Int) * 1566831265209650953128772956302310025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F04LogArgument / pow2z q11EdgeS001G008082F04LogK) = N3.frac (74670122126094902172083858825837413680711401) (100277200973417661000241469203347841600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100277200973417661000241469203347841600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818737127963 : Int)-1) * 100277200973417661000241469203347841600000000 < (74670122126094902172083858825837413680711401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51073338657964999531594815545177227991474175 rfl
  have hInt18 : (74670122126094902172083858825837413680711401 : Int) * 1099511627776 ≤ (818737127963 : Int) * 100277200973417661000241469203347841600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49203862315452661468646653658170613608525824 rfl
  have hBridge19 : (rup (q11EdgeS001G008082F04LogArgument / pow2z q11EdgeS001G008082F04LogK)) = N3.frac (818737127963) 1099511627776 := root129_rup_cert (818737127963 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G008082F04LogUp = N3.frac (818737127963) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818737127963 : Int) * 1099511627776 = (818737127963 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G008082F04LogArgument / pow2z q11EdgeS001G008082F04LogK)) = q11EdgeS001G008082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G008082F04LogY_exact : logCoordinate q11EdgeS001G008082F04LogDown = q11EdgeS001G008082F04LogY := by
  have hBridge1 : q11EdgeS001G008082F04LogDown = N3.frac (409368563981) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((409368563981 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-140387249907 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G008082F04LogDown - (1 : Rat)) = N3.frac (-140387249907) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((409368563981 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (959124377869 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G008082F04LogDown + (1 : Rat)) = N3.frac (959124377869) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-140387249907 : Int) * 549755813888 * (959124377869 : Int) = (-140387249907 : Int) * 549755813888 * (959124377869 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G008082F04LogDown - (1 : Rat)) / (q11EdgeS001G008082F04LogDown + (1 : Rat))) = N3.frac (-140387249907) (959124377869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G008082F04LogDown = ((q11EdgeS001G008082F04LogDown - (1 : Rat)) / (q11EdgeS001G008082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G008082F04LogDown = N3.frac (-140387249907) (959124377869) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hInt23 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-140387249907 : Int) * 959124377869 = (-140387249907 : Int) * 959124377869 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G008082F04LogDown = q11EdgeS001G008082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G008082F04LogH0 : Rat := ((36495779065772636675154490340052131046165920053991517423411898605930343708337426266211280049753733185588475417478919152436 : Rat) / 36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055)
def q11EdgeS001G008082F04LogH1 : Rat := ((39902028640035573758717654594246890259116395712022885314283080131966815031244076725924034429660407 : Rat) / 118163509244193440453357243573357910234646167610327560624034582695497410640039042725808105729469765)
def q11EdgeS001G008082F04LogH2 : Rat := ((8696588439525986911580946833053767800261293265308494821205003933022426016 : Rat) / 42816608760227930293962559360362991479828912021430426305780161072537195455)
def q11EdgeS001G008082F04LogH3 : Rat := ((1352372295823585073203735367611014117273653584865 : Rat) / 9308772212940250209994319647755001482941877987131)
def q11EdgeS001G008082F04LogH4 : Rat := ((10296492513876613510370612 : Rat) / 91072037650037033401134939)
def q11EdgeS001G008082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082F04LogP1 : Rat := ((19708579936450471508649 : Rat) / 919919572222596296981161)
def q11EdgeS001G008082F04LogP2 : Rat := ((388428123111458071570401588313032506081805201 : Rat) / 846252019358204564544938149795909225721988907921)
def q11EdgeS001G008082F04LogP3 : Rat := ((7655366713907596243677386776367191556781821518971895192703804683449 : Rat) / 778483795640507823526591988370236208724162036753280478286912019500676281)
def q11EdgeS001G008082F04LogP4 : Rat := ((150876406823890028079004404327492668333454823878513219029806580977973786152419502910650401 : Rat) / 716142480267839033050649961050654001422097985517136731054755046639378246303266925610958216542241)
def q11EdgeS001G008082F04LogP5 : Rat := ((2973559724413058015469840845388069661683151506026137313192459807094699766329346090207193012396645668788286818249 : Rat) / 658793484098419592867372895254903774537732385707545095111852733495652913433059254095610430932888176653294148840137721801)
def q11EdgeS001G008082F04LogP6 : Rat := ((58604639524404388515207137818792849054200753055279229229910291950892869046415683638807618593257213982867978951561671186860747094535601 : Rat) / 606037020074851947782593501044886603065817287440338784692953781442417869224540930159409136809617614783086704520884239483841082544919416355990961)
theorem q11EdgeS001G008082F04LogH6_exact : hsum (q11EdgeS001G008082F04LogY ^ 2) 6 0 = q11EdgeS001G008082F04LogH6 := by
  have hBridge1 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hInt2 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140387249907 : Int) * (-140387249907 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 959124377869 * 959124377869 := rfl
  have hBridge6 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04LogY ^ 2) = (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) := pow_two q11EdgeS001G008082F04LogY
  have hBridge8 : (q11EdgeS001G008082F04LogY ^ 2) = N3.frac (19708579936450471508649) (919919572222596296981161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G008082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G008082F04LogH5_exact : hsum (q11EdgeS001G008082F04LogY ^ 2) 5 1 = q11EdgeS001G008082F04LogH5 := by
  have hBridge1 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hInt2 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140387249907 : Int) * (-140387249907 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 959124377869 * 959124377869 := rfl
  have hBridge6 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04LogY ^ 2) = (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) := pow_two q11EdgeS001G008082F04LogY
  have hBridge8 : (q11EdgeS001G008082F04LogY ^ 2) = N3.frac (19708579936450471508649) (919919572222596296981161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19708579936450471508649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 919919572222596296981161 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH6)) = q11EdgeS001G008082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F04LogY ^ 2) 5 0 q11EdgeS001G008082F04LogH6 q11EdgeS001G008082F04LogH5 q11EdgeS001G008082F04LogH6_exact hBridge32
theorem q11EdgeS001G008082F04LogH4_exact : hsum (q11EdgeS001G008082F04LogY ^ 2) 4 2 = q11EdgeS001G008082F04LogH4 := by
  have hBridge1 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hInt2 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140387249907 : Int) * (-140387249907 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 959124377869 * 959124377869 := rfl
  have hBridge6 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04LogY ^ 2) = (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) := pow_two q11EdgeS001G008082F04LogY
  have hBridge8 : (q11EdgeS001G008082F04LogY ^ 2) = N3.frac (19708579936450471508649) (919919572222596296981161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F04LogH4 = N3.frac (10296492513876613510370612) (91072037650037033401134939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10119115294448559266792771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19708579936450471508649 : Int) * (1 : Int) * (10119115294448559266792771 : Int) = (19708579936450471508649 : Int) * 919919572222596296981161 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH5) = N3.frac (19708579936450471508649) (10119115294448559266792771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10119115294448559266792771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91072037650037033401134939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10119115294448559266792771 + (19708579936450471508649 : Int) * 9) * (91072037650037033401134939 : Int) = (10296492513876613510370612 : Int) * 9 * 10119115294448559266792771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH5)) = N3.frac (10296492513876613510370612) (91072037650037033401134939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91072037650037033401134939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91072037650037033401134939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10296492513876613510370612 : Int) * 91072037650037033401134939 = (10296492513876613510370612 : Int) * 91072037650037033401134939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH5)) = q11EdgeS001G008082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F04LogY ^ 2) 4 1 q11EdgeS001G008082F04LogH5 q11EdgeS001G008082F04LogH4 q11EdgeS001G008082F04LogH5_exact hBridge32
theorem q11EdgeS001G008082F04LogH3_exact : hsum (q11EdgeS001G008082F04LogY ^ 2) 3 3 = q11EdgeS001G008082F04LogH3 := by
  have hBridge1 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hInt2 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140387249907 : Int) * (-140387249907 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 959124377869 * 959124377869 := rfl
  have hBridge6 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04LogY ^ 2) = (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) := pow_two q11EdgeS001G008082F04LogY
  have hBridge8 : (q11EdgeS001G008082F04LogY ^ 2) = N3.frac (19708579936450471508649) (919919572222596296981161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F04LogH3 = N3.frac (1352372295823585073203735367611014117273653584865) (9308772212940250209994319647755001482941877987131) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F04LogH4 = N3.frac (10296492513876613510370612) (91072037650037033401134939) := rfl
  have hInt19 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91072037650037033401134939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9308772212940250209994319647755001482941877987131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19708579936450471508649 : Int) * (10296492513876613510370612 : Int) * (9308772212940250209994319647755001482941877987131 : Int) = (22547693974977900347403989360299619710528158132 : Int) * 919919572222596296981161 * 91072037650037033401134939 := rfl
  have hBridge23 : ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH4) = N3.frac (22547693974977900347403989360299619710528158132) (9308772212940250209994319647755001482941877987131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9308772212940250209994319647755001482941877987131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9308772212940250209994319647755001482941877987131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9308772212940250209994319647755001482941877987131 + (22547693974977900347403989360299619710528158132 : Int) * 7) * (9308772212940250209994319647755001482941877987131 : Int) = (1352372295823585073203735367611014117273653584865 : Int) * 7 * 9308772212940250209994319647755001482941877987131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH4)) = N3.frac (1352372295823585073203735367611014117273653584865) (9308772212940250209994319647755001482941877987131) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9308772212940250209994319647755001482941877987131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9308772212940250209994319647755001482941877987131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1352372295823585073203735367611014117273653584865 : Int) * 9308772212940250209994319647755001482941877987131 = (1352372295823585073203735367611014117273653584865 : Int) * 9308772212940250209994319647755001482941877987131 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH4)) = q11EdgeS001G008082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F04LogY ^ 2) 3 2 q11EdgeS001G008082F04LogH4 q11EdgeS001G008082F04LogH3 q11EdgeS001G008082F04LogH4_exact hBridge32
theorem q11EdgeS001G008082F04LogH2_exact : hsum (q11EdgeS001G008082F04LogY ^ 2) 2 4 = q11EdgeS001G008082F04LogH2 := by
  have hBridge1 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hInt2 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140387249907 : Int) * (-140387249907 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 959124377869 * 959124377869 := rfl
  have hBridge6 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04LogY ^ 2) = (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) := pow_two q11EdgeS001G008082F04LogY
  have hBridge8 : (q11EdgeS001G008082F04LogY ^ 2) = N3.frac (19708579936450471508649) (919919572222596296981161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F04LogH2 = N3.frac (8696588439525986911580946833053767800261293265308494821205003933022426016) (42816608760227930293962559360362991479828912021430426305780161072537195455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F04LogH3 = N3.frac (1352372295823585073203735367611014117273653584865) (9308772212940250209994319647755001482941877987131) := rfl
  have hInt19 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9308772212940250209994319647755001482941877987131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8563321752045586058792511872072598295965782404286085261156032214507439091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19708579936450471508649 : Int) * (1352372295823585073203735367611014117273653584865 : Int) * (8563321752045586058792511872072598295965782404286085261156032214507439091 : Int) = (26653337496080170557686992196233900859102172204481912009794343702997385 : Int) * 919919572222596296981161 * 9308772212940250209994319647755001482941877987131 := rfl
  have hBridge23 : ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH3) = N3.frac (26653337496080170557686992196233900859102172204481912009794343702997385) (8563321752045586058792511872072598295965782404286085261156032214507439091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8563321752045586058792511872072598295965782404286085261156032214507439091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42816608760227930293962559360362991479828912021430426305780161072537195455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8563321752045586058792511872072598295965782404286085261156032214507439091 + (26653337496080170557686992196233900859102172204481912009794343702997385 : Int) * 5) * (42816608760227930293962559360362991479828912021430426305780161072537195455 : Int) = (8696588439525986911580946833053767800261293265308494821205003933022426016 : Int) * 5 * 8563321752045586058792511872072598295965782404286085261156032214507439091 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH3)) = N3.frac (8696588439525986911580946833053767800261293265308494821205003933022426016) (42816608760227930293962559360362991479828912021430426305780161072537195455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42816608760227930293962559360362991479828912021430426305780161072537195455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42816608760227930293962559360362991479828912021430426305780161072537195455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8696588439525986911580946833053767800261293265308494821205003933022426016 : Int) * 42816608760227930293962559360362991479828912021430426305780161072537195455 = (8696588439525986911580946833053767800261293265308494821205003933022426016 : Int) * 42816608760227930293962559360362991479828912021430426305780161072537195455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH3)) = q11EdgeS001G008082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F04LogY ^ 2) 2 3 q11EdgeS001G008082F04LogH3 q11EdgeS001G008082F04LogH2 q11EdgeS001G008082F04LogH3_exact hBridge32
theorem q11EdgeS001G008082F04LogH1_exact : hsum (q11EdgeS001G008082F04LogY ^ 2) 1 5 = q11EdgeS001G008082F04LogH1 := by
  have hBridge1 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hInt2 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140387249907 : Int) * (-140387249907 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 959124377869 * 959124377869 := rfl
  have hBridge6 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04LogY ^ 2) = (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) := pow_two q11EdgeS001G008082F04LogY
  have hBridge8 : (q11EdgeS001G008082F04LogY ^ 2) = N3.frac (19708579936450471508649) (919919572222596296981161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F04LogH1 = N3.frac (39902028640035573758717654594246890259116395712022885314283080131966815031244076725924034429660407) (118163509244193440453357243573357910234646167610327560624034582695497410640039042725808105729469765) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F04LogH2 = N3.frac (8696588439525986911580946833053767800261293265308494821205003933022426016) (42816608760227930293962559360362991479828912021430426305780161072537195455) := rfl
  have hInt19 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42816608760227930293962559360362991479828912021430426305780161072537195455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39387836414731146817785747857785970078215389203442520208011527565165803546679680908602701909823255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19708579936450471508649 : Int) * (8696588439525986911580946833053767800261293265308494821205003933022426016 : Int) * (39387836414731146817785747857785970078215389203442520208011527565165803546679680908602701909823255 : Int) = (171397408434808980310635578820306726967002169526788368757184188933670494854798605773777506612384 : Int) * 919919572222596296981161 * 42816608760227930293962559360362991479828912021430426305780161072537195455 := rfl
  have hBridge23 : ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH2) = N3.frac (171397408434808980310635578820306726967002169526788368757184188933670494854798605773777506612384) (39387836414731146817785747857785970078215389203442520208011527565165803546679680908602701909823255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39387836414731146817785747857785970078215389203442520208011527565165803546679680908602701909823255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (118163509244193440453357243573357910234646167610327560624034582695497410640039042725808105729469765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39387836414731146817785747857785970078215389203442520208011527565165803546679680908602701909823255 + (171397408434808980310635578820306726967002169526788368757184188933670494854798605773777506612384 : Int) * 3) * (118163509244193440453357243573357910234646167610327560624034582695497410640039042725808105729469765 : Int) = (39902028640035573758717654594246890259116395712022885314283080131966815031244076725924034429660407 : Int) * 3 * 39387836414731146817785747857785970078215389203442520208011527565165803546679680908602701909823255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH2)) = N3.frac (39902028640035573758717654594246890259116395712022885314283080131966815031244076725924034429660407) (118163509244193440453357243573357910234646167610327560624034582695497410640039042725808105729469765) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (118163509244193440453357243573357910234646167610327560624034582695497410640039042725808105729469765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (118163509244193440453357243573357910234646167610327560624034582695497410640039042725808105729469765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39902028640035573758717654594246890259116395712022885314283080131966815031244076725924034429660407 : Int) * 118163509244193440453357243573357910234646167610327560624034582695497410640039042725808105729469765 = (39902028640035573758717654594246890259116395712022885314283080131966815031244076725924034429660407 : Int) * 118163509244193440453357243573357910234646167610327560624034582695497410640039042725808105729469765 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH2)) = q11EdgeS001G008082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F04LogY ^ 2) 1 4 q11EdgeS001G008082F04LogH2 q11EdgeS001G008082F04LogH1 q11EdgeS001G008082F04LogH2_exact hBridge32
theorem q11EdgeS001G008082F04LogH0_exact : hsum (q11EdgeS001G008082F04LogY ^ 2) 0 6 = q11EdgeS001G008082F04LogH0 := by
  have hBridge1 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hInt2 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-140387249907 : Int) * (-140387249907 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 959124377869 * 959124377869 := rfl
  have hBridge6 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04LogY ^ 2) = (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) := pow_two q11EdgeS001G008082F04LogY
  have hBridge8 : (q11EdgeS001G008082F04LogY ^ 2) = N3.frac (19708579936450471508649) (919919572222596296981161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G008082F04LogH0 = N3.frac (36495779065772636675154490340052131046165920053991517423411898605930343708337426266211280049753733185588475417478919152436) (36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G008082F04LogH1 = N3.frac (39902028640035573758717654594246890259116395712022885314283080131966815031244076725924034429660407) (118163509244193440453357243573357910234646167610327560624034582695497410640039042725808105729469765) := rfl
  have hInt19 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (118163509244193440453357243573357910234646167610327560624034582695497410640039042725808105729469765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (19708579936450471508649 : Int) * (39902028640035573758717654594246890259116395712022885314283080131966815031244076725924034429660407 : Int) * (36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055 : Int) = (262137440359559067448981101032423446590638840076537192259998263669433469519167290952706348444883469657297231271344453381 : Int) * 919919572222596296981161 * 118163509244193440453357243573357910234646167610327560624034582695497410640039042725808105729469765 := rfl
  have hBridge23 : ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH1) = N3.frac (262137440359559067448981101032423446590638840076537192259998263669433469519167290952706348444883469657297231271344453381) (36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055 + (262137440359559067448981101032423446590638840076537192259998263669433469519167290952706348444883469657297231271344453381 : Int) * 1) * (36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055 : Int) = (36495779065772636675154490340052131046165920053991517423411898605930343708337426266211280049753733185588475417478919152436 : Int) * 1 * 36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH1)) = N3.frac (36495779065772636675154490340052131046165920053991517423411898605930343708337426266211280049753733185588475417478919152436) (36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (36495779065772636675154490340052131046165920053991517423411898605930343708337426266211280049753733185588475417478919152436 : Int) * 36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055 = (36495779065772636675154490340052131046165920053991517423411898605930343708337426266211280049753733185588475417478919152436 : Int) * 36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G008082F04LogY ^ 2) * q11EdgeS001G008082F04LogH1)) = q11EdgeS001G008082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G008082F04LogY ^ 2) 0 5 q11EdgeS001G008082F04LogH1 q11EdgeS001G008082F04LogH0 q11EdgeS001G008082F04LogH1_exact hBridge32
theorem q11EdgeS001G008082F04LogP0_exact : (q11EdgeS001G008082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G008082F04LogP0 := by
  have hBridge1 : q11EdgeS001G008082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G008082F04LogP1_exact : (q11EdgeS001G008082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G008082F04LogP1 := by
  have hBridge1 : q11EdgeS001G008082F04LogP1 = N3.frac (19708579936450471508649) (919919572222596296981161) := rfl
  have hBridge2 : q11EdgeS001G008082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hInt4 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140387249907 : Int) * (-140387249907 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 959124377869 * 959124377869 := rfl
  have hBridge8 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F04LogY ^ 2) = (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) := pow_two q11EdgeS001G008082F04LogY
  have hBridge10 : (q11EdgeS001G008082F04LogY ^ 2) = N3.frac (19708579936450471508649) (919919572222596296981161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (19708579936450471508649 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 1 * 919919572222596296981161 := rfl
  have hBridge15 : (q11EdgeS001G008082F04LogP0 * (q11EdgeS001G008082F04LogY ^ 2)) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19708579936450471508649 : Int) * 919919572222596296981161 = (19708579936450471508649 : Int) * 919919572222596296981161 := rfl
  have hBridge19 : (q11EdgeS001G008082F04LogP0 * (q11EdgeS001G008082F04LogY ^ 2)) = q11EdgeS001G008082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F04LogY ^ 2) 0 q11EdgeS001G008082F04LogP0 q11EdgeS001G008082F04LogP1 q11EdgeS001G008082F04LogP0_exact hBridge19
theorem q11EdgeS001G008082F04LogP2_exact : (q11EdgeS001G008082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G008082F04LogP2 := by
  have hBridge1 : q11EdgeS001G008082F04LogP2 = N3.frac (388428123111458071570401588313032506081805201) (846252019358204564544938149795909225721988907921) := rfl
  have hBridge2 : q11EdgeS001G008082F04LogP1 = N3.frac (19708579936450471508649) (919919572222596296981161) := rfl
  have hBridge3 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hInt4 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140387249907 : Int) * (-140387249907 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 959124377869 * 959124377869 := rfl
  have hBridge8 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F04LogY ^ 2) = (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) := pow_two q11EdgeS001G008082F04LogY
  have hBridge10 : (q11EdgeS001G008082F04LogY ^ 2) = N3.frac (19708579936450471508649) (919919572222596296981161) := hBridge9.trans hBridge8
  have hInt11 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (846252019358204564544938149795909225721988907921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19708579936450471508649 : Int) * (19708579936450471508649 : Int) * (846252019358204564544938149795909225721988907921 : Int) = (388428123111458071570401588313032506081805201 : Int) * 919919572222596296981161 * 919919572222596296981161 := rfl
  have hBridge15 : (q11EdgeS001G008082F04LogP1 * (q11EdgeS001G008082F04LogY ^ 2)) = N3.frac (388428123111458071570401588313032506081805201) (846252019358204564544938149795909225721988907921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (846252019358204564544938149795909225721988907921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (846252019358204564544938149795909225721988907921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (388428123111458071570401588313032506081805201 : Int) * 846252019358204564544938149795909225721988907921 = (388428123111458071570401588313032506081805201 : Int) * 846252019358204564544938149795909225721988907921 := rfl
  have hBridge19 : (q11EdgeS001G008082F04LogP1 * (q11EdgeS001G008082F04LogY ^ 2)) = q11EdgeS001G008082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F04LogY ^ 2) 1 q11EdgeS001G008082F04LogP1 q11EdgeS001G008082F04LogP2 q11EdgeS001G008082F04LogP1_exact hBridge19
theorem q11EdgeS001G008082F04LogP3_exact : (q11EdgeS001G008082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G008082F04LogP3 := by
  have hBridge1 : q11EdgeS001G008082F04LogP3 = N3.frac (7655366713907596243677386776367191556781821518971895192703804683449) (778483795640507823526591988370236208724162036753280478286912019500676281) := rfl
  have hBridge2 : q11EdgeS001G008082F04LogP2 = N3.frac (388428123111458071570401588313032506081805201) (846252019358204564544938149795909225721988907921) := rfl
  have hBridge3 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hInt4 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140387249907 : Int) * (-140387249907 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 959124377869 * 959124377869 := rfl
  have hBridge8 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F04LogY ^ 2) = (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) := pow_two q11EdgeS001G008082F04LogY
  have hBridge10 : (q11EdgeS001G008082F04LogY ^ 2) = N3.frac (19708579936450471508649) (919919572222596296981161) := hBridge9.trans hBridge8
  have hInt11 : (846252019358204564544938149795909225721988907921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (778483795640507823526591988370236208724162036753280478286912019500676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (388428123111458071570401588313032506081805201 : Int) * (19708579936450471508649 : Int) * (778483795640507823526591988370236208724162036753280478286912019500676281 : Int) = (7655366713907596243677386776367191556781821518971895192703804683449 : Int) * 846252019358204564544938149795909225721988907921 * 919919572222596296981161 := rfl
  have hBridge15 : (q11EdgeS001G008082F04LogP2 * (q11EdgeS001G008082F04LogY ^ 2)) = N3.frac (7655366713907596243677386776367191556781821518971895192703804683449) (778483795640507823526591988370236208724162036753280478286912019500676281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (778483795640507823526591988370236208724162036753280478286912019500676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (778483795640507823526591988370236208724162036753280478286912019500676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7655366713907596243677386776367191556781821518971895192703804683449 : Int) * 778483795640507823526591988370236208724162036753280478286912019500676281 = (7655366713907596243677386776367191556781821518971895192703804683449 : Int) * 778483795640507823526591988370236208724162036753280478286912019500676281 := rfl
  have hBridge19 : (q11EdgeS001G008082F04LogP2 * (q11EdgeS001G008082F04LogY ^ 2)) = q11EdgeS001G008082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F04LogY ^ 2) 2 q11EdgeS001G008082F04LogP2 q11EdgeS001G008082F04LogP3 q11EdgeS001G008082F04LogP2_exact hBridge19
theorem q11EdgeS001G008082F04LogP4_exact : (q11EdgeS001G008082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G008082F04LogP4 := by
  have hBridge1 : q11EdgeS001G008082F04LogP4 = N3.frac (150876406823890028079004404327492668333454823878513219029806580977973786152419502910650401) (716142480267839033050649961050654001422097985517136731054755046639378246303266925610958216542241) := rfl
  have hBridge2 : q11EdgeS001G008082F04LogP3 = N3.frac (7655366713907596243677386776367191556781821518971895192703804683449) (778483795640507823526591988370236208724162036753280478286912019500676281) := rfl
  have hBridge3 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hInt4 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140387249907 : Int) * (-140387249907 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 959124377869 * 959124377869 := rfl
  have hBridge8 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F04LogY ^ 2) = (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) := pow_two q11EdgeS001G008082F04LogY
  have hBridge10 : (q11EdgeS001G008082F04LogY ^ 2) = N3.frac (19708579936450471508649) (919919572222596296981161) := hBridge9.trans hBridge8
  have hInt11 : (778483795640507823526591988370236208724162036753280478286912019500676281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (716142480267839033050649961050654001422097985517136731054755046639378246303266925610958216542241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7655366713907596243677386776367191556781821518971895192703804683449 : Int) * (19708579936450471508649 : Int) * (716142480267839033050649961050654001422097985517136731054755046639378246303266925610958216542241 : Int) = (150876406823890028079004404327492668333454823878513219029806580977973786152419502910650401 : Int) * 778483795640507823526591988370236208724162036753280478286912019500676281 * 919919572222596296981161 := rfl
  have hBridge15 : (q11EdgeS001G008082F04LogP3 * (q11EdgeS001G008082F04LogY ^ 2)) = N3.frac (150876406823890028079004404327492668333454823878513219029806580977973786152419502910650401) (716142480267839033050649961050654001422097985517136731054755046639378246303266925610958216542241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (716142480267839033050649961050654001422097985517136731054755046639378246303266925610958216542241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (716142480267839033050649961050654001422097985517136731054755046639378246303266925610958216542241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150876406823890028079004404327492668333454823878513219029806580977973786152419502910650401 : Int) * 716142480267839033050649961050654001422097985517136731054755046639378246303266925610958216542241 = (150876406823890028079004404327492668333454823878513219029806580977973786152419502910650401 : Int) * 716142480267839033050649961050654001422097985517136731054755046639378246303266925610958216542241 := rfl
  have hBridge19 : (q11EdgeS001G008082F04LogP3 * (q11EdgeS001G008082F04LogY ^ 2)) = q11EdgeS001G008082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F04LogY ^ 2) 3 q11EdgeS001G008082F04LogP3 q11EdgeS001G008082F04LogP4 q11EdgeS001G008082F04LogP3_exact hBridge19
theorem q11EdgeS001G008082F04LogP5_exact : (q11EdgeS001G008082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G008082F04LogP5 := by
  have hBridge1 : q11EdgeS001G008082F04LogP5 = N3.frac (2973559724413058015469840845388069661683151506026137313192459807094699766329346090207193012396645668788286818249) (658793484098419592867372895254903774537732385707545095111852733495652913433059254095610430932888176653294148840137721801) := rfl
  have hBridge2 : q11EdgeS001G008082F04LogP4 = N3.frac (150876406823890028079004404327492668333454823878513219029806580977973786152419502910650401) (716142480267839033050649961050654001422097985517136731054755046639378246303266925610958216542241) := rfl
  have hBridge3 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hInt4 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140387249907 : Int) * (-140387249907 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 959124377869 * 959124377869 := rfl
  have hBridge8 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F04LogY ^ 2) = (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) := pow_two q11EdgeS001G008082F04LogY
  have hBridge10 : (q11EdgeS001G008082F04LogY ^ 2) = N3.frac (19708579936450471508649) (919919572222596296981161) := hBridge9.trans hBridge8
  have hInt11 : (716142480267839033050649961050654001422097985517136731054755046639378246303266925610958216542241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (658793484098419592867372895254903774537732385707545095111852733495652913433059254095610430932888176653294148840137721801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150876406823890028079004404327492668333454823878513219029806580977973786152419502910650401 : Int) * (19708579936450471508649 : Int) * (658793484098419592867372895254903774537732385707545095111852733495652913433059254095610430932888176653294148840137721801 : Int) = (2973559724413058015469840845388069661683151506026137313192459807094699766329346090207193012396645668788286818249 : Int) * 716142480267839033050649961050654001422097985517136731054755046639378246303266925610958216542241 * 919919572222596296981161 := rfl
  have hBridge15 : (q11EdgeS001G008082F04LogP4 * (q11EdgeS001G008082F04LogY ^ 2)) = N3.frac (2973559724413058015469840845388069661683151506026137313192459807094699766329346090207193012396645668788286818249) (658793484098419592867372895254903774537732385707545095111852733495652913433059254095610430932888176653294148840137721801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (658793484098419592867372895254903774537732385707545095111852733495652913433059254095610430932888176653294148840137721801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (658793484098419592867372895254903774537732385707545095111852733495652913433059254095610430932888176653294148840137721801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2973559724413058015469840845388069661683151506026137313192459807094699766329346090207193012396645668788286818249 : Int) * 658793484098419592867372895254903774537732385707545095111852733495652913433059254095610430932888176653294148840137721801 = (2973559724413058015469840845388069661683151506026137313192459807094699766329346090207193012396645668788286818249 : Int) * 658793484098419592867372895254903774537732385707545095111852733495652913433059254095610430932888176653294148840137721801 := rfl
  have hBridge19 : (q11EdgeS001G008082F04LogP4 * (q11EdgeS001G008082F04LogY ^ 2)) = q11EdgeS001G008082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F04LogY ^ 2) 4 q11EdgeS001G008082F04LogP4 q11EdgeS001G008082F04LogP5 q11EdgeS001G008082F04LogP4_exact hBridge19
theorem q11EdgeS001G008082F04LogP6_exact : (q11EdgeS001G008082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G008082F04LogP6 := by
  have hBridge1 : q11EdgeS001G008082F04LogP6 = N3.frac (58604639524404388515207137818792849054200753055279229229910291950892869046415683638807618593257213982867978951561671186860747094535601) (606037020074851947782593501044886603065817287440338784692953781442417869224540930159409136809617614783086704520884239483841082544919416355990961) := rfl
  have hBridge2 : q11EdgeS001G008082F04LogP5 = N3.frac (2973559724413058015469840845388069661683151506026137313192459807094699766329346090207193012396645668788286818249) (658793484098419592867372895254903774537732385707545095111852733495652913433059254095610430932888176653294148840137721801) := rfl
  have hBridge3 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hInt4 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-140387249907 : Int) * (-140387249907 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 959124377869 * 959124377869 := rfl
  have hBridge8 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F04LogY ^ 2) = (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) := pow_two q11EdgeS001G008082F04LogY
  have hBridge10 : (q11EdgeS001G008082F04LogY ^ 2) = N3.frac (19708579936450471508649) (919919572222596296981161) := hBridge9.trans hBridge8
  have hInt11 : (658793484098419592867372895254903774537732385707545095111852733495652913433059254095610430932888176653294148840137721801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (606037020074851947782593501044886603065817287440338784692953781442417869224540930159409136809617614783086704520884239483841082544919416355990961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2973559724413058015469840845388069661683151506026137313192459807094699766329346090207193012396645668788286818249 : Int) * (19708579936450471508649 : Int) * (606037020074851947782593501044886603065817287440338784692953781442417869224540930159409136809617614783086704520884239483841082544919416355990961 : Int) = (58604639524404388515207137818792849054200753055279229229910291950892869046415683638807618593257213982867978951561671186860747094535601 : Int) * 658793484098419592867372895254903774537732385707545095111852733495652913433059254095610430932888176653294148840137721801 * 919919572222596296981161 := rfl
  have hBridge15 : (q11EdgeS001G008082F04LogP5 * (q11EdgeS001G008082F04LogY ^ 2)) = N3.frac (58604639524404388515207137818792849054200753055279229229910291950892869046415683638807618593257213982867978951561671186860747094535601) (606037020074851947782593501044886603065817287440338784692953781442417869224540930159409136809617614783086704520884239483841082544919416355990961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (606037020074851947782593501044886603065817287440338784692953781442417869224540930159409136809617614783086704520884239483841082544919416355990961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (606037020074851947782593501044886603065817287440338784692953781442417869224540930159409136809617614783086704520884239483841082544919416355990961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (58604639524404388515207137818792849054200753055279229229910291950892869046415683638807618593257213982867978951561671186860747094535601 : Int) * 606037020074851947782593501044886603065817287440338784692953781442417869224540930159409136809617614783086704520884239483841082544919416355990961 = (58604639524404388515207137818792849054200753055279229229910291950892869046415683638807618593257213982867978951561671186860747094535601 : Int) * 606037020074851947782593501044886603065817287440338784692953781442417869224540930159409136809617614783086704520884239483841082544919416355990961 := rfl
  have hBridge19 : (q11EdgeS001G008082F04LogP5 * (q11EdgeS001G008082F04LogY ^ 2)) = q11EdgeS001G008082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F04LogY ^ 2) 5 q11EdgeS001G008082F04LogP5 q11EdgeS001G008082F04LogP6 q11EdgeS001G008082F04LogP5_exact hBridge19
def q11EdgeS001G008082F04LogPositive : QI := ⟨((531067519635 : Rat) / 137438953472), ((2124270078573 : Rat) / 549755813888)⟩
theorem q11EdgeS001G008082F04LogPositive_exact : logPos q11EdgeS001G008082F04LogArgument q11EdgeS001G008082F04LogK = q11EdgeS001G008082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G008082F04LogArgument q11EdgeS001G008082F04LogK q11EdgeS001G008082F04LogDown q11EdgeS001G008082F04LogUp q11EdgeS001G008082F04LogY q11EdgeS001G008082F04LogH0 q11EdgeS001G008082F04LogP6 q11EdgeS001G008082F04LogPositive
    q11EdgeS001G008082F04LogDown_exact q11EdgeS001G008082F04LogUp_exact q11EdgeS001G008082F04LogY_exact q11EdgeS001G008082F04LogH0_exact q11EdgeS001G008082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F04LogDown = N3.frac (409368563981) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G008082F04LogUp = N3.frac (818737127963) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G008082F04LogY = N3.frac (-140387249907) (959124377869) := rfl
  have hBridge7 : q11EdgeS001G008082F04LogH0 = N3.frac (36495779065772636675154490340052131046165920053991517423411898605930343708337426266211280049753733185588475417478919152436) (36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055) := rfl
  have hBridge8 : q11EdgeS001G008082F04LogP6 = N3.frac (58604639524404388515207137818792849054200753055279229229910291950892869046415683638807618593257213982867978951561671186860747094535601) (606037020074851947782593501044886603065817287440338784692953781442417869224540930159409136809617614783086704520884239483841082544919416355990961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (409368563981 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 409368563980 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G008082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (959124377869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 959124377868 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-140387249907 : Int) * 1 < (0 : Int) * 959124377869 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 140387249906 rfl
  have hBridge16 : q11EdgeS001G008082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G008082F04LogY) = N3.frac (140387249907) (959124377869) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-140387249907) (959124377869))
  have hInt18 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (34752568981902620000627161389438608670872932962926928520063000229008083701684214853402604964676135114816508655866523919726471777213795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-140387249907 : Int) * (36495779065772636675154490340052131046165920053991517423411898605930343708337426266211280049753733185588475417478919152436 : Int) * (34752568981902620000627161389438608670872932962926928520063000229008083701684214853402604964676135114816508655866523919726471777213795 : Int) = (-5123542056257282134957227013202115932586008372806290089378670942188088074416771380715788882407140734531408509292739178957281359823452 : Int) * 959124377869 * 36233641625413077607705509239019707599575281213914980231151900342260910238818258975258573701308849715931178186207574699055 := rfl
  have hBridge22 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogH0) = N3.frac (-5123542056257282134957227013202115932586008372806290089378670942188088074416771380715788882407140734531408509292739178957281359823452) (34752568981902620000627161389438608670872932962926928520063000229008083701684214853402604964676135114816508655866523919726471777213795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (34752568981902620000627161389438608670872932962926928520063000229008083701684214853402604964676135114816508655866523919726471777213795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34752568981902620000627161389438608670872932962926928520063000229008083701684214853402604964676135114816508655866523919726471777213795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5123542056257282134957227013202115932586008372806290089378670942188088074416771380715788882407140734531408509292739178957281359823452 : Int) * (34752568981902620000627161389438608670872932962926928520063000229008083701684214853402604964676135114816508655866523919726471777213795 : Int) = (-10247084112514564269914454026404231865172016745612580178757341884376176148833542761431577764814281469062817018585478357914562719646904 : Int) * 1 * 34752568981902620000627161389438608670872932962926928520063000229008083701684214853402604964676135114816508655866523919726471777213795 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogH0)) = N3.frac (-10247084112514564269914454026404231865172016745612580178757341884376176148833542761431577764814281469062817018585478357914562719646904) (34752568981902620000627161389438608670872932962926928520063000229008083701684214853402604964676135114816508655866523919726471777213795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (606037020074851947782593501044886603065817287440338784692953781442417869224540930159409136809617614783086704520884239483841082544919416355990961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (581264879844875038229262865756999464609154753876240084323220835813930036267116421106269867339158802274611732857078525912706283974359310459178413500112442109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140387249907 : Int) * (58604639524404388515207137818792849054200753055279229229910291950892869046415683638807618593257213982867978951561671186860747094535601 : Int) * (581264879844875038229262865756999464609154753876240084323220835813930036267116421106269867339158802274611732857078525912706283974359310459178413500112442109 : Int) = (8227344174622208515811905126837062581236609707319078939565755315301327778603383361605536274947140284543461777660904180832380997169293571695439107 : Int) * 959124377869 * 606037020074851947782593501044886603065817287440338784692953781442417869224540930159409136809617614783086704520884239483841082544919416355990961 := rfl
  have hBridge32 : ((-q11EdgeS001G008082F04LogY) * q11EdgeS001G008082F04LogP6) = N3.frac (8227344174622208515811905126837062581236609707319078939565755315301327778603383361605536274947140284543461777660904180832380997169293571695439107) (581264879844875038229262865756999464609154753876240084323220835813930036267116421106269867339158802274611732857078525912706283974359310459178413500112442109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (959124377869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-140387249907 : Int) * (-140387249907 : Int) * (919919572222596296981161 : Int) = (19708579936450471508649 : Int) * 959124377869 * 959124377869 := rfl
  have hBridge37 : (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) = N3.frac (19708579936450471508649) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G008082F04LogY ^ 2) = (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogY) := pow_two q11EdgeS001G008082F04LogY
  have hBridge39 : (q11EdgeS001G008082F04LogY ^ 2) = N3.frac (19708579936450471508649) (919919572222596296981161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 919919572222596296981161 - (19708579936450471508649 : Int) * 1) * (919919572222596296981161 : Int) = (900210992286145825472512 : Int) * 1 * 919919572222596296981161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G008082F04LogY ^ 2)) = N3.frac (900210992286145825472512) (919919572222596296981161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (581264879844875038229262865756999464609154753876240084323220835813930036267116421106269867339158802274611732857078525912706283974359310459178413500112442109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (919919572222596296981161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (568811720139841638850555613109970156902394958835117350539944309362174169208888991465804450643446958800224061316070539376244386220341843353136221891831267328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (900210992286145825472512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (8227344174622208515811905126837062581236609707319078939565755315301327778603383361605536274947140284543461777660904180832380997169293571695439107 : Int) * 919919572222596296981161 * (568811720139841638850555613109970156902394958835117350539944309362174169208888991465804450643446958800224061316070539376244386220341843353136221891831267328 : Int) = (8227344174622208515811905126837062581236609707319078939565755315301327778603383361605536274947140284543461777660904180832380997169293571695439107 : Int) * 581264879844875038229262865756999464609154753876240084323220835813930036267116421106269867339158802274611732857078525912706283974359310459178413500112442109 * (900210992286145825472512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G008082F04LogY) * q11EdgeS001G008082F04LogP6) / ((1 : Rat) - (q11EdgeS001G008082F04LogY ^ 2))) = N3.frac (8227344174622208515811905126837062581236609707319078939565755315301327778603383361605536274947140284543461777660904180832380997169293571695439107) (568811720139841638850555613109970156902394958835117350539944309362174169208888991465804450643446958800224061316070539376244386220341843353136221891831267328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (568811720139841638850555613109970156902394958835117350539944309362174169208888991465804450643446958800224061316070539376244386220341843353136221891831267328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (284405860069920819425277806554985078451197479417558675269972154681087084604444495732902225321723479400112030658035269688122193110170921676568110945915633664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (8227344174622208515811905126837062581236609707319078939565755315301327778603383361605536274947140284543461777660904180832380997169293571695439107 : Int) * (284405860069920819425277806554985078451197479417558675269972154681087084604444495732902225321723479400112030658035269688122193110170921676568110945915633664 : Int) = (8227344174622208515811905126837062581236609707319078939565755315301327778603383361605536274947140284543461777660904180832380997169293571695439107 : Int) * 1 * 568811720139841638850555613109970156902394958835117350539944309362174169208888991465804450643446958800224061316070539376244386220341843353136221891831267328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G008082F04LogY) * q11EdgeS001G008082F04LogP6) / ((1 : Rat) - (q11EdgeS001G008082F04LogY ^ 2)))) = N3.frac (8227344174622208515811905126837062581236609707319078939565755315301327778603383361605536274947140284543461777660904180832380997169293571695439107) (284405860069920819425277806554985078451197479417558675269972154681087084604444495732902225321723479400112030658035269688122193110170921676568110945915633664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G008082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G008082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G008082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G008082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((818737127963 : Int) * 549755813888 - (409368563981 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G008082F04LogUp - q11EdgeS001G008082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818737127962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (409368563981 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (818737127962 : Int) = (1 : Int) * 1099511627776 * (409368563981 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G008082F04LogUp - q11EdgeS001G008082F04LogDown) / q11EdgeS001G008082F04LogDown) = N3.frac (1) (818737127962) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (34752568981902620000627161389438608670872932962926928520063000229008083701684214853402604964676135114816508655866523919726471777213795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (284405860069920819425277806554985078451197479417558675269972154681087084604444495732902225321723479400112030658035269688122193110170921676568110945915633664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10247084112514564269914454026404231865172016745612580178757341884376176148833542761431577764814281469062817018585478357914562719646904 : Int) * 284405860069920819425277806554985078451197479417558675269972154681087084604444495732902225321723479400112030658035269688122193110170921676568110945915633664 - (8227344174622208515811905126837062581236609707319078939565755315301327778603383361605536274947140284543461777660904180832380997169293571695439107 : Int) * 34752568981902620000627161389438608670872932962926928520063000229008083701684214853402604964676135114816508655866523919726471777213795) * (15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520 : Int) = (-4612268878935671858568816188344866621706208770309895711933534805250859235264096945356382377572733982565218732735107111516245424911044314019961603224048102309 : Int) * 34752568981902620000627161389438608670872932962926928520063000229008083701684214853402604964676135114816508655866523919726471777213795 * 284405860069920819425277806554985078451197479417558675269972154681087084604444495732902225321723479400112030658035269688122193110170921676568110945915633664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082F04LogY) * q11EdgeS001G008082F04LogP6) / ((1 : Rat) - (q11EdgeS001G008082F04LogY ^ 2))))) = N3.frac (-4612268878935671858568816188344866621706208770309895711933534805250859235264096945356382377572733982565218732735107111516245424911044314019961603224048102309) (15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G008082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1491768103012623316611316619923036509973131310268948282227370119806269612621731497317278136510352265072456520671075804981872617822589940281986818506752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4612268878935671858568816188344866621706208770309895711933534805250859235264096945356382377572733982565218732735107111516245424911044314019961603224048102309 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520) * (1491768103012623316611316619923036509973131310268948282227370119806269612621731497317278136510352265072456520671075804981872617822589940281986818506752000000000000000000000 : Int) = (5764228890894667660008306463392152145140662506009652346255181358850439501513692324707246792226826233264568171917722201691595691340333397704586101324657039474791709541398379 : Int) * 15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082F04LogY) * q11EdgeS001G008082F04LogP6) / ((1 : Rat) - (q11EdgeS001G008082F04LogY ^ 2))))) + ((q11EdgeS001G008082F04LogK : Rat) * L2.lo)) = N3.frac (5764228890894667660008306463392152145140662506009652346255181358850439501513692324707246792226826233264568171917722201691595691340333397704586101324657039474791709541398379) (1491768103012623316611316619923036509973131310268948282227370119806269612621731497317278136510352265072456520671075804981872617822589940281986818506752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (34752568981902620000627161389438608670872932962926928520063000229008083701684214853402604964676135114816508655866523919726471777213795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (284405860069920819425277806554985078451197479417558675269972154681087084604444495732902225321723479400112030658035269688122193110170921676568110945915633664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10247084112514564269914454026404231865172016745612580178757341884376176148833542761431577764814281469062817018585478357914562719646904 : Int) * 284405860069920819425277806554985078451197479417558675269972154681087084604444495732902225321723479400112030658035269688122193110170921676568110945915633664 + (8227344174622208515811905126837062581236609707319078939565755315301327778603383361605536274947140284543461777660904180832380997169293571695439107 : Int) * 34752568981902620000627161389438608670872932962926928520063000229008083701684214853402604964676135114816508655866523919726471777213795) * (15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520 : Int) = (-4612268878030663999360373251605557057754131886373868644128436121898626150580950889710010207796124992321033301435326315973545965019482404331339310337549800539 : Int) * 34752568981902620000627161389438608670872932962926928520063000229008083701684214853402604964676135114816508655866523919726471777213795 * 284405860069920819425277806554985078451197479417558675269972154681087084604444495732902225321723479400112030658035269688122193110170921676568110945915633664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F04LogY) * q11EdgeS001G008082F04LogP6) / ((1 : Rat) - (q11EdgeS001G008082F04LogY ^ 2))))) = N3.frac (-4612268878030663999360373251605557057754131886373868644128436121898626150580950889710010207796124992321033301435326315973545965019482404331339310337549800539) (15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818737127962 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4612268878030663999360373251605557057754131886373868644128436121898626150580950889710010207796124992321033301435326315973545965019482404331339310337549800539 : Int) * 818737127962 + (1 : Int) * 15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520) * (15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520 : Int) = (-4612268878011558572515028513204352685574041935136602560947972564979406916553017420267659574463030384622538423284950109929661467256099757861118478654343615579 : Int) * 15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520 * 818737127962 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F04LogY) * q11EdgeS001G008082F04LogP6) / ((1 : Rat) - (q11EdgeS001G008082F04LogY ^ 2))))) + ((q11EdgeS001G008082F04LogUp - q11EdgeS001G008082F04LogDown) / q11EdgeS001G008082F04LogDown)) = N3.frac (-4612268878011558572515028513204352685574041935136602560947972564979406916553017420267659574463030384622538423284950109929661467256099757861118478654343615579) (15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G008082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1491768103012623316611316619923036509973131310268948282227370119806269612621731497317278136510352265072456520671075804981872617822589940281986818506752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4612268878011558572515028513204352685574041935136602560947972564979406916553017420267659574463030384622538423284950109929661467256099757861118478654343615579 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520) * (1491768103012623316611316619923036509973131310268948282227370119806269612621731497317278136510352265072456520671075804981872617822589940281986818506752000000000000000000000 : Int) = (5764228890982797970653185004286048992535844973597737351717299260507472151655424572644781271466210911297876014535360384311512695713130047175480290043077153122564257893845141 : Int) * 15642322303845645068390279360524179314815861367965727139848468507459789653244447265309622392694791367006161686191939832846720621059400692211246102025359851520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F04LogY) * q11EdgeS001G008082F04LogP6) / ((1 : Rat) - (q11EdgeS001G008082F04LogY ^ 2))))) + ((q11EdgeS001G008082F04LogUp - q11EdgeS001G008082F04LogDown) / q11EdgeS001G008082F04LogDown)) + ((q11EdgeS001G008082F04LogK : Rat) * L2.hi)) = N3.frac (5764228890982797970653185004286048992535844973597737351717299260507472151655424572644781271466210911297876014535360384311512695713130047175480290043077153122564257893845141) (1491768103012623316611316619923036509973131310268948282227370119806269612621731497317278136510352265072456520671075804981872617822589940281986818506752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1491768103012623316611316619923036509973131310268948282227370119806269612621731497317278136510352265072456520671075804981872617822589940281986818506752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4248540157080 : Int) * 1491768103012623316611316619923036509973131310268948282227370119806269612621731497317278136510352265072456520671075804981872617822589940281986818506752000000000000000000000 ≤ (5764228890894667660008306463392152145140662506009652346255181358850439501513692324707246792226826233264568171917722201691595691340333397704586101324657039474791709541398379 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 858857035564291531934768135637756960220481578224812666711201265567977656970010496930480253955805257612682013828421047940968854646148854653738197261160676412722153577775104 rfl
  have hInt115 : (5764228890894667660008306463392152145140662506009652346255181358850439501513692324707246792226826233264568171917722201691595691340333397704586101324657039474791709541398379 : Int) * 1099511627776 < ((4248540157080 : Int)+1) * 1491768103012623316611316619923036509973131310268948282227370119806269612621731497317278136510352265072456520671075804981872617822589940281986818506752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 632911067448331784676548484285279549752649732044135615516168854238291955651721000386797882554547007459774506842654757040903763176441085628248621245591323587277846422224895 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082F04LogY) * q11EdgeS001G008082F04LogP6) / ((1 : Rat) - (q11EdgeS001G008082F04LogY ^ 2))))) + ((q11EdgeS001G008082F04LogK : Rat) * L2.lo))) = N3.frac (4248540157080) 1099511627776 := root129_rdn_cert (4248540157080 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1491768103012623316611316619923036509973131310268948282227370119806269612621731497317278136510352265072456520671075804981872617822589940281986818506752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4248540157146 : Int)-1) * 1491768103012623316611316619923036509973131310268948282227370119806269612621731497317278136510352265072456520671075804981872617822589940281986818506752000000000000000000000 < (5764228890982797970653185004286048992535844973597737351717299260507472151655424572644781271466210911297876014535360384311512695713130047175480290043077153122564257893845141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 794231653298720728259492623952124290278651429054279477285600313475593874707617207927727093818884410129191111243791520074602689359561308373629466203588432019128392578236415 rfl
  have hInt119 : (5764228890982797970653185004286048992535844973597737351717299260507472151655424572644781271466210911297876014535360384311512695713130047175480290043077153122564257893845141 : Int) * 1099511627776 ≤ (4248540157146 : Int) * 1491768103012623316611316619923036509973131310268948282227370119806269612621731497317278136510352265072456520671075804981872617822589940281986818506752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 697536449713902588351823995970912219694479881214668804941769806330675737914114289389551042691467854943265409427284284907269928463028631908357352303163567980871607421763584 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F04LogY) * q11EdgeS001G008082F04LogP6) / ((1 : Rat) - (q11EdgeS001G008082F04LogY ^ 2))))) + ((q11EdgeS001G008082F04LogUp - q11EdgeS001G008082F04LogDown) / q11EdgeS001G008082F04LogDown)) + ((q11EdgeS001G008082F04LogK : Rat) * L2.hi))) = N3.frac (4248540157146) 1099511627776 := root129_rup_cert (4248540157146 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G008082F04LogPositive.lo = N3.frac (531067519635) (137438953472) := rfl
  have hBridge122 : q11EdgeS001G008082F04LogPositive.hi = N3.frac (2124270078573) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4248540157080 : Int) * 137438953472 = (531067519635 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G008082F04LogY) * q11EdgeS001G008082F04LogP6) / ((1 : Rat) - (q11EdgeS001G008082F04LogY ^ 2))))) + ((q11EdgeS001G008082F04LogK : Rat) * L2.lo))) = q11EdgeS001G008082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4248540157146 : Int) * 549755813888 = (2124270078573 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G008082F04LogY * q11EdgeS001G008082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G008082F04LogY) * q11EdgeS001G008082F04LogP6) / ((1 : Rat) - (q11EdgeS001G008082F04LogY ^ 2))))) + ((q11EdgeS001G008082F04LogUp - q11EdgeS001G008082F04LogDown) / q11EdgeS001G008082F04LogDown)) + ((q11EdgeS001G008082F04LogK : Rat) * L2.hi))) = q11EdgeS001G008082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G008082F04LogValue : QI := ⟨((531067519635 : Rat) / 137438953472), ((2124270078573 : Rat) / 549755813888)⟩
theorem q11EdgeS001G008082F04LogValue_exact : logI q11EdgeS001G008082F04LogArgument = q11EdgeS001G008082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G008082F04LogArgument q11EdgeS001G008082F04LogK q11EdgeS001G008082F04LogPositive q11EdgeS001G008082F04LogValue q11EdgeS001G008082F04LogK_exact q11EdgeS001G008082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F04LogArgument = N3.frac (74670122126094902172083858825837413680711401) (1566831265209650953128772956302310025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1566831265209650953128772956302310025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566831265209650953128772956302310024999999 rfl
  have hInt7 : (0 : Int) * 1566831265209650953128772956302310025000000 < (74670122126094902172083858825837413680711401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74670122126094902172083858825837413680711400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G008082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082F04LogPositive.lo = N3.frac (531067519635) (137438953472) := rfl
  have hBridge10 : q11EdgeS001G008082F04LogPositive.hi = N3.frac (2124270078573) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G008082F04LogValue.lo = N3.frac (531067519635) (137438953472) := rfl
  have hBridge12 : q11EdgeS001G008082F04LogValue.hi = N3.frac (2124270078573) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (531067519635 : Int) * 137438953472 = (531067519635 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS001G008082F04LogPositive.lo = q11EdgeS001G008082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2124270078573 : Int) * 549755813888 = (2124270078573 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G008082F04LogPositive.hi = q11EdgeS001G008082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G008082F04AtanMagnitude : Rat := ((8640530839685047045549 : Rat) / 106531378225000000000)
def q11EdgeS001G008082F04AtanReduced : Rat := ((106531378225000000000 : Rat) / 8640530839685047045549)
def q11EdgeS001G008082F04AtanRatio : Rat := ((106531378225000000000 : Rat) / 8640530839685047045549)
def q11EdgeS001G008082F04AtanDown : Rat := ((13556168163 : Rat) / 1099511627776)
def q11EdgeS001G008082F04AtanUp : Rat := ((3389042041 : Rat) / 274877906944)
def q11EdgeS001G008082F04AtanIndex : Nat := 0
theorem q11EdgeS001G008082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G008082F04AtanArgument = q11EdgeS001G008082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G008082F04AtanArgument = N3.frac (8640530839685047045549) (106531378225000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (0 : Int) * 106531378225000000000 ≤ (8640530839685047045549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8640530839685047045549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G008082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G008082F04AtanMagnitude = N3.frac (8640530839685047045549) (106531378225000000000) := rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8640530839685047045549 : Int) * 106531378225000000000 = (8640530839685047045549 : Int) * 106531378225000000000 := rfl
  have hBridge11 : q11EdgeS001G008082F04AtanArgument = q11EdgeS001G008082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G008082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G008082F04AtanMagnitude = q11EdgeS001G008082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G008082F04AtanMagnitude = N3.frac (8640530839685047045549) (106531378225000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt5 : (1 : Int) * 106531378225000000000 < (8640530839685047045549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8533999461460047045548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G008082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (106531378225000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8640530839685047045549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8640530839685047045549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 106531378225000000000 * (8640530839685047045549 : Int) = (106531378225000000000 : Int) * 1 * (8640530839685047045549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G008082F04AtanMagnitude) = N3.frac (106531378225000000000) (8640530839685047045549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G008082F04AtanReduced = N3.frac (106531378225000000000) (8640530839685047045549) := rfl
  have hInt14 : (8640530839685047045549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8640530839685047045549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (106531378225000000000 : Int) * 8640530839685047045549 = (106531378225000000000 : Int) * 8640530839685047045549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G008082F04AtanMagnitude) = q11EdgeS001G008082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G008082F04AtanIndex_exact : atIdx q11EdgeS001G008082F04AtanReduced = q11EdgeS001G008082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G008082F04AtanReduced = N3.frac (106531378225000000000) (8640530839685047045549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8640530839685047045549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8640530839685047045548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (106531378225000000000 : Int) * 8 < (1 : Int) * 8640530839685047045549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7788279813885047045548 rfl
  have hBridge13 : q11EdgeS001G008082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G008082F04AtanIndex]
theorem q11EdgeS001G008082F04AtanRatio_exact : (q11EdgeS001G008082F04AtanReduced - (q11EdgeS001G008082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G008082F04AtanReduced * ((q11EdgeS001G008082F04AtanIndex : Rat) / 4)) = q11EdgeS001G008082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G008082F04AtanReduced = N3.frac (106531378225000000000) (8640530839685047045549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G008082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G008082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G008082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G008082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8640530839685047045549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8640530839685047045549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((106531378225000000000 : Int) * 1 - (0 : Int) * 8640530839685047045549) * (8640530839685047045549 : Int) = (106531378225000000000 : Int) * 8640530839685047045549 * 1 := rfl
  have hBridge16 : (q11EdgeS001G008082F04AtanReduced - ((q11EdgeS001G008082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (106531378225000000000) (8640530839685047045549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8640530839685047045549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106531378225000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8640530839685047045549 * 1 := rfl
  have hBridge22 : (q11EdgeS001G008082F04AtanReduced * ((q11EdgeS001G008082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G008082F04AtanReduced * ((q11EdgeS001G008082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8640530839685047045549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8640530839685047045549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (106531378225000000000 : Int) * 1 * (8640530839685047045549 : Int) = (106531378225000000000 : Int) * 8640530839685047045549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082F04AtanReduced - ((q11EdgeS001G008082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082F04AtanReduced * ((q11EdgeS001G008082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (106531378225000000000) (8640530839685047045549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G008082F04AtanRatio = N3.frac (106531378225000000000) (8640530839685047045549) := rfl
  have hInt35 : (8640530839685047045549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8640530839685047045549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (106531378225000000000 : Int) * 8640530839685047045549 = (106531378225000000000 : Int) * 8640530839685047045549 := rfl
  have hBridge38 : ((q11EdgeS001G008082F04AtanReduced - ((q11EdgeS001G008082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G008082F04AtanReduced * ((q11EdgeS001G008082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G008082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G008082F04AtanDown_exact : rdn q11EdgeS001G008082F04AtanRatio = q11EdgeS001G008082F04AtanDown := by
  have hBridge1 : q11EdgeS001G008082F04AtanRatio = N3.frac (106531378225000000000) (8640530839685047045549) := rfl
  have hInt2 : 0 < (8640530839685047045549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (13556168163 : Int) * 8640530839685047045549 ≤ (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1032379871571435343513 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 < ((13556168163 : Int)+1) * 8640530839685047045549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7608150968113611702035 rfl
  have hBridge5 : (rdn q11EdgeS001G008082F04AtanRatio) = N3.frac (13556168163) 1099511627776 := root129_rdn_cert (13556168163 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13556168163 : Int) * 1099511627776 = (13556168163 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G008082F04AtanRatio) = q11EdgeS001G008082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G008082F04AtanUp_exact : rup q11EdgeS001G008082F04AtanRatio = q11EdgeS001G008082F04AtanUp := by
  have hBridge1 : q11EdgeS001G008082F04AtanRatio = N3.frac (106531378225000000000) (8640530839685047045549) := rfl
  have hInt2 : 0 < (8640530839685047045549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((13556168164 : Int)-1) * 8640530839685047045549 < (106531378225000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1032379871571435343512 rfl
  have hInt4 : (106531378225000000000 : Int) * 1099511627776 ≤ (13556168164 : Int) * 8640530839685047045549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7608150968113611702036 rfl
  have hBridge5 : (rup q11EdgeS001G008082F04AtanRatio) = N3.frac (13556168164) 1099511627776 := root129_rup_cert (13556168164 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G008082F04AtanUp = N3.frac (3389042041) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (13556168164 : Int) * 274877906944 = (3389042041 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G008082F04AtanRatio) = q11EdgeS001G008082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G008082F04AtanH0 : Rat := ((994115833014329055135492490007527374814595771744938186043645485491938983907732781724657210203058126895229373728763681221157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G008082F04AtanH1 : Rat := ((822280012901780415051068510734370601216638876281855072728409575351037800236901685679822693922045961 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G008082F04AtanH2 : Rat := ((136032453850128039654044051846592280085427180201829280731242783982496673557 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G008082F04AtanH3 : Rat := ((16074617511198044652478284669971144647008441467831 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G008082F04AtanH4 : Rat := ((13296530088503549108616815 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G008082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G008082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G008082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G008082F04AtanP1 : Rat := ((183769695263534794569 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G008082F04AtanP2 : Rat := ((33771300897252442709116160858525031895761 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G008082F04AtanP3 : Rat := ((6206141674541220578944558466422452536758623715888547756922009 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G008082F04AtanP4 : Rat := ((1140500764292763641986695153878791306121159282532441897388351587137442389569769121 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G008082F04AtanP5 : Rat := ((209589477901909699818665119450519515703212184782068578834593173227181524141118635489929668595494703849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G008082F04AtanP6 : Rat := ((38516194484477305455921382183060907798525520448855776891476753851085607738163622334202564538941347982018003592773708596081 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G008082F04AtanH6_exact : hsum (-q11EdgeS001G008082F04AtanDown ^ 2) 6 0 = q11EdgeS001G008082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13556168163 : Int) * (13556168163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183769695263534794569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04AtanDown ^ 2) = (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) := pow_two q11EdgeS001G008082F04AtanDown
  have hBridge8 : (q11EdgeS001G008082F04AtanDown ^ 2) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F04AtanDown ^ 2)) = N3.frac (-183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G008082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G008082F04AtanH5_exact : hsum (-q11EdgeS001G008082F04AtanDown ^ 2) 5 1 = q11EdgeS001G008082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13556168163 : Int) * (13556168163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183769695263534794569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04AtanDown ^ 2) = (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) := pow_two q11EdgeS001G008082F04AtanDown
  have hBridge8 : (q11EdgeS001G008082F04AtanDown ^ 2) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F04AtanDown ^ 2)) = N3.frac (-183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-183769695263534794569 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH6)) = q11EdgeS001G008082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F04AtanDown ^ 2) 5 0 q11EdgeS001G008082F04AtanH6 q11EdgeS001G008082F04AtanH5 q11EdgeS001G008082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4057ace3dcd4a4b4 : q11EdgeS001G008082F04AtanH4 = N3.frac (13296530088503549108616815) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F04AtanH4_exact : hsum (-q11EdgeS001G008082F04AtanDown ^ 2) 4 2 = q11EdgeS001G008082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13556168163 : Int) * (13556168163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183769695263534794569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04AtanDown ^ 2) = (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) := pow_two q11EdgeS001G008082F04AtanDown
  have hBridge8 : (q11EdgeS001G008082F04AtanDown ^ 2) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F04AtanDown ^ 2)) = N3.frac (-183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F04AtanH4 = N3.frac (13296530088503549108616815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4057ace3dcd4a4b4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-183769695263534794569 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-183769695263534794569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH5) = N3.frac (-183769695263534794569) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-183769695263534794569 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296530088503549108616815 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH5)) = N3.frac (13296530088503549108616815) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296530088503549108616815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296530088503549108616815 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH5)) = q11EdgeS001G008082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F04AtanDown ^ 2) 4 1 q11EdgeS001G008082F04AtanH5 q11EdgeS001G008082F04AtanH4 q11EdgeS001G008082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_91dd70250b8f75d0 : q11EdgeS001G008082F04AtanH3 = N3.frac (16074617511198044652478284669971144647008441467831) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F04AtanH3_exact : hsum (-q11EdgeS001G008082F04AtanDown ^ 2) 3 3 = q11EdgeS001G008082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13556168163 : Int) * (13556168163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183769695263534794569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04AtanDown ^ 2) = (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) := pow_two q11EdgeS001G008082F04AtanDown
  have hBridge8 : (q11EdgeS001G008082F04AtanDown ^ 2) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F04AtanDown ^ 2)) = N3.frac (-183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F04AtanH3 = N3.frac (16074617511198044652478284669971144647008441467831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91dd70250b8f75d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F04AtanH4 = N3.frac (13296530088503549108616815) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4057ace3dcd4a4b4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-183769695263534794569 : Int) * (13296530088503549108616815 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-271499920269635394606927129709795600973786415 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH4) = N3.frac (-271499920269635394606927129709795600973786415) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-271499920269635394606927129709795600973786415 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16074617511198044652478284669971144647008441467831 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH4)) = N3.frac (16074617511198044652478284669971144647008441467831) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16074617511198044652478284669971144647008441467831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16074617511198044652478284669971144647008441467831 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH4)) = q11EdgeS001G008082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F04AtanDown ^ 2) 3 2 q11EdgeS001G008082F04AtanH4 q11EdgeS001G008082F04AtanH3 q11EdgeS001G008082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1af15bdc8e9f7101 : q11EdgeS001G008082F04AtanH2 = N3.frac (136032453850128039654044051846592280085427180201829280731242783982496673557) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F04AtanH2_exact : hsum (-q11EdgeS001G008082F04AtanDown ^ 2) 2 4 = q11EdgeS001G008082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13556168163 : Int) * (13556168163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183769695263534794569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04AtanDown ^ 2) = (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) := pow_two q11EdgeS001G008082F04AtanDown
  have hBridge8 : (q11EdgeS001G008082F04AtanDown ^ 2) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F04AtanDown ^ 2)) = N3.frac (-183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F04AtanH2 = N3.frac (136032453850128039654044051846592280085427180201829280731242783982496673557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1af15bdc8e9f7101
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F04AtanH3 = N3.frac (16074617511198044652478284669971144647008441467831) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_91dd70250b8f75d0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-183769695263534794569 : Int) * (16074617511198044652478284669971144647008441467831 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-2954027561510744773971142122489126657815971518675808824178703407009839 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH3) = N3.frac (-2954027561510744773971142122489126657815971518675808824178703407009839) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-2954027561510744773971142122489126657815971518675808824178703407009839 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136032453850128039654044051846592280085427180201829280731242783982496673557 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH3)) = N3.frac (136032453850128039654044051846592280085427180201829280731242783982496673557) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136032453850128039654044051846592280085427180201829280731242783982496673557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136032453850128039654044051846592280085427180201829280731242783982496673557 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH3)) = q11EdgeS001G008082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F04AtanDown ^ 2) 2 3 q11EdgeS001G008082F04AtanH3 q11EdgeS001G008082F04AtanH2 q11EdgeS001G008082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2c8e8f50ec0decbe : q11EdgeS001G008082F04AtanH1 = N3.frac (822280012901780415051068510734370601216638876281855072728409575351037800236901685679822693922045961) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F04AtanH1_exact : hsum (-q11EdgeS001G008082F04AtanDown ^ 2) 1 5 = q11EdgeS001G008082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13556168163 : Int) * (13556168163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183769695263534794569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04AtanDown ^ 2) = (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) := pow_two q11EdgeS001G008082F04AtanDown
  have hBridge8 : (q11EdgeS001G008082F04AtanDown ^ 2) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F04AtanDown ^ 2)) = N3.frac (-183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F04AtanH1 = N3.frac (822280012901780415051068510734370601216638876281855072728409575351037800236901685679822693922045961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2c8e8f50ec0decbe
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F04AtanH2 = N3.frac (136032453850128039654044051846592280085427180201829280731242783982496673557) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1af15bdc8e9f7101
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-183769695263534794569 : Int) * (136032453850128039654044051846592280085427180201829280731242783982496673557 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-24998642589988890338282046968987635134121608485414567067147886838931396214975359672569849511933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH2) = N3.frac (-24998642589988890338282046968987635134121608485414567067147886838931396214975359672569849511933) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-24998642589988890338282046968987635134121608485414567067147886838931396214975359672569849511933 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822280012901780415051068510734370601216638876281855072728409575351037800236901685679822693922045961 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH2)) = N3.frac (822280012901780415051068510734370601216638876281855072728409575351037800236901685679822693922045961) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822280012901780415051068510734370601216638876281855072728409575351037800236901685679822693922045961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822280012901780415051068510734370601216638876281855072728409575351037800236901685679822693922045961 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH2)) = q11EdgeS001G008082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F04AtanDown ^ 2) 1 4 q11EdgeS001G008082F04AtanH2 q11EdgeS001G008082F04AtanH1 q11EdgeS001G008082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_44eb99fcbcbe1870 : q11EdgeS001G008082F04AtanH0 = N3.frac (994115833014329055135492490007527374814595771744938186043645485491938983907732781724657210203058126895229373728763681221157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F04AtanH0_exact : hsum (-q11EdgeS001G008082F04AtanDown ^ 2) 0 6 = q11EdgeS001G008082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13556168163 : Int) * (13556168163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183769695263534794569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G008082F04AtanDown ^ 2) = (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) := pow_two q11EdgeS001G008082F04AtanDown
  have hBridge8 : (q11EdgeS001G008082F04AtanDown ^ 2) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G008082F04AtanDown ^ 2)) = N3.frac (-183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G008082F04AtanH0 = N3.frac (994115833014329055135492490007527374814595771744938186043645485491938983907732781724657210203058126895229373728763681221157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44eb99fcbcbe1870
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G008082F04AtanH1 = N3.frac (822280012901780415051068510734370601216638876281855072728409575351037800236901685679822693922045961) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2c8e8f50ec0decbe
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-183769695263534794569 : Int) * (822280012901780415051068510734370601216638876281855072728409575351037800236901685679822693922045961 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-50370049130751882036391213632196802340958494312866396158366776210350568751078207756250809794938207593347480744103728603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH1) = N3.frac (-50370049130751882036391213632196802340958494312866396158366776210350568751078207756250809794938207593347480744103728603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-50370049130751882036391213632196802340958494312866396158366776210350568751078207756250809794938207593347480744103728603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994115833014329055135492490007527374814595771744938186043645485491938983907732781724657210203058126895229373728763681221157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH1)) = N3.frac (994115833014329055135492490007527374814595771744938186043645485491938983907732781724657210203058126895229373728763681221157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994115833014329055135492490007527374814595771744938186043645485491938983907732781724657210203058126895229373728763681221157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994115833014329055135492490007527374814595771744938186043645485491938983907732781724657210203058126895229373728763681221157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G008082F04AtanDown ^ 2)) * q11EdgeS001G008082F04AtanH1)) = q11EdgeS001G008082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G008082F04AtanDown ^ 2) 0 5 q11EdgeS001G008082F04AtanH1 q11EdgeS001G008082F04AtanH0 q11EdgeS001G008082F04AtanH1_exact hBridge33
theorem q11EdgeS001G008082F04AtanP0_exact : (q11EdgeS001G008082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G008082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G008082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G008082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f5ea040d0d90cc5c : q11EdgeS001G008082F04AtanP1 = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F04AtanP1_exact : (q11EdgeS001G008082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G008082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G008082F04AtanP1 = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f5ea040d0d90cc5c
  have hBridge2 : q11EdgeS001G008082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13556168163 : Int) * (13556168163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183769695263534794569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F04AtanDown ^ 2) = (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) := pow_two q11EdgeS001G008082F04AtanDown
  have hBridge10 : (q11EdgeS001G008082F04AtanDown ^ 2) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (183769695263534794569 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183769695263534794569 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F04AtanP0 * (q11EdgeS001G008082F04AtanDown ^ 2)) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (183769695263534794569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (183769695263534794569 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F04AtanP0 * (q11EdgeS001G008082F04AtanDown ^ 2)) = q11EdgeS001G008082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F04AtanDown ^ 2) 0 q11EdgeS001G008082F04AtanP0 q11EdgeS001G008082F04AtanP1 q11EdgeS001G008082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_93d1d8cadb853575 : q11EdgeS001G008082F04AtanP2 = N3.frac (33771300897252442709116160858525031895761) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F04AtanP2_exact : (q11EdgeS001G008082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G008082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G008082F04AtanP2 = N3.frac (33771300897252442709116160858525031895761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_93d1d8cadb853575
  have hBridge2 : q11EdgeS001G008082F04AtanP1 = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f5ea040d0d90cc5c
  have hBridge3 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13556168163 : Int) * (13556168163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183769695263534794569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F04AtanDown ^ 2) = (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) := pow_two q11EdgeS001G008082F04AtanDown
  have hBridge10 : (q11EdgeS001G008082F04AtanDown ^ 2) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (183769695263534794569 : Int) * (183769695263534794569 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (33771300897252442709116160858525031895761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F04AtanP1 * (q11EdgeS001G008082F04AtanDown ^ 2)) = N3.frac (33771300897252442709116160858525031895761) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33771300897252442709116160858525031895761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (33771300897252442709116160858525031895761 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F04AtanP1 * (q11EdgeS001G008082F04AtanDown ^ 2)) = q11EdgeS001G008082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F04AtanDown ^ 2) 1 q11EdgeS001G008082F04AtanP1 q11EdgeS001G008082F04AtanP2 q11EdgeS001G008082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a3b123fe0cb7ab1a : q11EdgeS001G008082F04AtanP3 = N3.frac (6206141674541220578944558466422452536758623715888547756922009) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F04AtanP3_exact : (q11EdgeS001G008082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G008082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G008082F04AtanP3 = N3.frac (6206141674541220578944558466422452536758623715888547756922009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a3b123fe0cb7ab1a
  have hBridge2 : q11EdgeS001G008082F04AtanP2 = N3.frac (33771300897252442709116160858525031895761) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_93d1d8cadb853575
  have hBridge3 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13556168163 : Int) * (13556168163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183769695263534794569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F04AtanDown ^ 2) = (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) := pow_two q11EdgeS001G008082F04AtanDown
  have hBridge10 : (q11EdgeS001G008082F04AtanDown ^ 2) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33771300897252442709116160858525031895761 : Int) * (183769695263534794569 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (6206141674541220578944558466422452536758623715888547756922009 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F04AtanP2 * (q11EdgeS001G008082F04AtanDown ^ 2)) = N3.frac (6206141674541220578944558466422452536758623715888547756922009) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6206141674541220578944558466422452536758623715888547756922009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (6206141674541220578944558466422452536758623715888547756922009 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F04AtanP2 * (q11EdgeS001G008082F04AtanDown ^ 2)) = q11EdgeS001G008082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F04AtanDown ^ 2) 2 q11EdgeS001G008082F04AtanP2 q11EdgeS001G008082F04AtanP3 q11EdgeS001G008082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6184c60a6e577bff : q11EdgeS001G008082F04AtanP4 = N3.frac (1140500764292763641986695153878791306121159282532441897388351587137442389569769121) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F04AtanP4_exact : (q11EdgeS001G008082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G008082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G008082F04AtanP4 = N3.frac (1140500764292763641986695153878791306121159282532441897388351587137442389569769121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6184c60a6e577bff
  have hBridge2 : q11EdgeS001G008082F04AtanP3 = N3.frac (6206141674541220578944558466422452536758623715888547756922009) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a3b123fe0cb7ab1a
  have hBridge3 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13556168163 : Int) * (13556168163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183769695263534794569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F04AtanDown ^ 2) = (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) := pow_two q11EdgeS001G008082F04AtanDown
  have hBridge10 : (q11EdgeS001G008082F04AtanDown ^ 2) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6206141674541220578944558466422452536758623715888547756922009 : Int) * (183769695263534794569 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1140500764292763641986695153878791306121159282532441897388351587137442389569769121 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F04AtanP3 * (q11EdgeS001G008082F04AtanDown ^ 2)) = N3.frac (1140500764292763641986695153878791306121159282532441897388351587137442389569769121) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1140500764292763641986695153878791306121159282532441897388351587137442389569769121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1140500764292763641986695153878791306121159282532441897388351587137442389569769121 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F04AtanP3 * (q11EdgeS001G008082F04AtanDown ^ 2)) = q11EdgeS001G008082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F04AtanDown ^ 2) 3 q11EdgeS001G008082F04AtanP3 q11EdgeS001G008082F04AtanP4 q11EdgeS001G008082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_44a9bb0c8eb05b6c : q11EdgeS001G008082F04AtanP5 = N3.frac (209589477901909699818665119450519515703212184782068578834593173227181524141118635489929668595494703849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F04AtanP5_exact : (q11EdgeS001G008082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G008082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G008082F04AtanP5 = N3.frac (209589477901909699818665119450519515703212184782068578834593173227181524141118635489929668595494703849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44a9bb0c8eb05b6c
  have hBridge2 : q11EdgeS001G008082F04AtanP4 = N3.frac (1140500764292763641986695153878791306121159282532441897388351587137442389569769121) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6184c60a6e577bff
  have hBridge3 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13556168163 : Int) * (13556168163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183769695263534794569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F04AtanDown ^ 2) = (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) := pow_two q11EdgeS001G008082F04AtanDown
  have hBridge10 : (q11EdgeS001G008082F04AtanDown ^ 2) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1140500764292763641986695153878791306121159282532441897388351587137442389569769121 : Int) * (183769695263534794569 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (209589477901909699818665119450519515703212184782068578834593173227181524141118635489929668595494703849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F04AtanP4 * (q11EdgeS001G008082F04AtanDown ^ 2)) = N3.frac (209589477901909699818665119450519515703212184782068578834593173227181524141118635489929668595494703849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (209589477901909699818665119450519515703212184782068578834593173227181524141118635489929668595494703849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (209589477901909699818665119450519515703212184782068578834593173227181524141118635489929668595494703849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F04AtanP4 * (q11EdgeS001G008082F04AtanDown ^ 2)) = q11EdgeS001G008082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F04AtanDown ^ 2) 4 q11EdgeS001G008082F04AtanP4 q11EdgeS001G008082F04AtanP5 q11EdgeS001G008082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7ecd0814964b4af2 : q11EdgeS001G008082F04AtanP6 = N3.frac (38516194484477305455921382183060907798525520448855776891476753851085607738163622334202564538941347982018003592773708596081) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F04AtanP6_exact : (q11EdgeS001G008082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G008082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G008082F04AtanP6 = N3.frac (38516194484477305455921382183060907798525520448855776891476753851085607738163622334202564538941347982018003592773708596081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7ecd0814964b4af2
  have hBridge2 : q11EdgeS001G008082F04AtanP5 = N3.frac (209589477901909699818665119450519515703212184782068578834593173227181524141118635489929668595494703849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44a9bb0c8eb05b6c
  have hBridge3 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13556168163 : Int) * (13556168163 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (183769695263534794569 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G008082F04AtanDown ^ 2) = (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanDown) := pow_two q11EdgeS001G008082F04AtanDown
  have hBridge10 : (q11EdgeS001G008082F04AtanDown ^ 2) = N3.frac (183769695263534794569) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (209589477901909699818665119450519515703212184782068578834593173227181524141118635489929668595494703849 : Int) * (183769695263534794569 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (38516194484477305455921382183060907798525520448855776891476753851085607738163622334202564538941347982018003592773708596081 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G008082F04AtanP5 * (q11EdgeS001G008082F04AtanDown ^ 2)) = N3.frac (38516194484477305455921382183060907798525520448855776891476753851085607738163622334202564538941347982018003592773708596081) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38516194484477305455921382183060907798525520448855776891476753851085607738163622334202564538941347982018003592773708596081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (38516194484477305455921382183060907798525520448855776891476753851085607738163622334202564538941347982018003592773708596081 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G008082F04AtanP5 * (q11EdgeS001G008082F04AtanDown ^ 2)) = q11EdgeS001G008082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G008082F04AtanDown ^ 2) 5 q11EdgeS001G008082F04AtanP5 q11EdgeS001G008082F04AtanP6 q11EdgeS001G008082F04AtanP5_exact hBridge19
def q11EdgeS001G008082F04AtanSeries : QI := ⟨((211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053 : Rat) / (5005 * 2 ^ 520)), ((211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G008082F04AtanShifted : QI := ⟨((211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053 : Rat) / (5005 * 2 ^ 520)), ((211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G008082F04AtanPositive : QI := ⟨((510657496722591433363075848021675151229556899098435550075568387998378473694330645634925495332057890273803540986028578254549078506909208231525079477143468122431016353883843673 : Rat) / (95462799072265625 * 2 ^ 520)), ((510657496722889444219327139752214404647376097471300487317670504673863202534047950155235420911705363251444111188041516918728155533451497110575518046021014225391504340047795111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G008082F04AtanValue : QI := ⟨((856776672423 : Rat) / 549755813888), ((107097084053 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_0ec11a5e10c249b4 : q11EdgeS001G008082F04AtanSeries.lo = N3.frac (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a82aa7080f99fad1 : q11EdgeS001G008082F04AtanSeries.hi = N3.frac (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F04AtanSeries_exact : atser q11EdgeS001G008082F04AtanRatio = q11EdgeS001G008082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G008082F04AtanRatio q11EdgeS001G008082F04AtanDown q11EdgeS001G008082F04AtanUp q11EdgeS001G008082F04AtanH0 q11EdgeS001G008082F04AtanP6 q11EdgeS001G008082F04AtanSeries
    q11EdgeS001G008082F04AtanDown_exact q11EdgeS001G008082F04AtanUp_exact q11EdgeS001G008082F04AtanH0_exact q11EdgeS001G008082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F04AtanDown = N3.frac (13556168163) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G008082F04AtanUp = N3.frac (3389042041) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G008082F04AtanH0 = N3.frac (994115833014329055135492490007527374814595771744938186043645485491938983907732781724657210203058126895229373728763681221157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_44eb99fcbcbe1870
  have hBridge7 : q11EdgeS001G008082F04AtanP6 = N3.frac (38516194484477305455921382183060907798525520448855776891476753851085607738163622334202564538941347982018003592773708596081) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7ecd0814964b4af2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (13556168163 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13556168163 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G008082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (13556168163 : Int) * (994115833014329055135492490007527374814595771744938186043645485491938983907732781724657210203058126895229373728763681221157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (13476401405843071860033634944365638228812591228643145994047837858884501646788576465127226305043095345055522472724294812720929485424591 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanH0) = N3.frac (13476401405843071860033634944365638228812591228643145994047837858884501646788576465127226305043095345055522472724294812720929485424591) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13556168163 : Int) * (38516194484477305455921382183060907798525520448855776891476753851085607738163622334202564538941347982018003592773708596081 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (522132009430387445917587640980965716188250078651784152474868276610674358607600137171672551395749475238136756797178565333632678769203 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanP6) = N3.frac (522132009430387445917587640980965716188250078651784152474868276610674358607600137171672551395749475238136756797178565333632678769203) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (522132009430387445917587640980965716188250078651784152474868276610674358607600137171672551395749475238136756797178565333632678769203 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (522132009430387445917587640980965716188250078651784152474868276610674358607600137171672551395749475238136756797178565333632678769203 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanP6) / (13 : Rat)) = N3.frac (522132009430387445917587640980965716188250078651784152474868276610674358607600137171672551395749475238136756797178565333632678769203) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((13476401405843071860033634944365638228812591228643145994047837858884501646788576465127226305043095345055522472724294812720929485424591 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (522132009430387445917587640980965716188250078651784152474868276610674358607600137171672551395749475238136756797178565333632678769203 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanH0) - ((q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanP6) / (13 : Rat))) = N3.frac (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((13476401405843071860033634944365638228812591228643145994047837858884501646788576465127226305043095345055522472724294812720929485424591 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (522132009430387445917587640980965716188250078651784152474868276610674358607600137171672551395749475238136756797178565333632678769203 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (211795604995189494603343606937119661939844609300430301120378853115082603421061038455849252534075683114191288033299727422412976884815721545631125025502715805363 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanH0) + ((q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanP6) / (13 : Rat))) = N3.frac (211795604995189494603343606937119661939844609300430301120378853115082603421061038455849252534075683114191288033299727422412976884815721545631125025502715805363) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((3389042041 : Int) * 1099511627776 - (13556168163 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G008082F04AtanUp - q11EdgeS001G008082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((211795604995189494603343606937119661939844609300430301120378853115082603421061038455849252534075683114191288033299727422412976884815721545631125025502715805363 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanH0) + ((q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G008082F04AtanUp - q11EdgeS001G008082F04AtanDown)) = N3.frac (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G008082F04AtanSeries.lo = N3.frac (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ec11a5e10c249b4
  have hBridge52 : q11EdgeS001G008082F04AtanSeries.hi = N3.frac (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a82aa7080f99fad1
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanH0) - ((q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanP6) / (13 : Rat))) = q11EdgeS001G008082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanH0) + ((q11EdgeS001G008082F04AtanDown * q11EdgeS001G008082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G008082F04AtanUp - q11EdgeS001G008082F04AtanDown)) = q11EdgeS001G008082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e0f2d3aa6726a8e6 : q11EdgeS001G008082F04AtanShifted.lo = N3.frac (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d524c974c71a5cf : q11EdgeS001G008082F04AtanShifted.hi = N3.frac (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F04AtanShifted_exact : atanS q11EdgeS001G008082F04AtanReduced = q11EdgeS001G008082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G008082F04AtanReduced q11EdgeS001G008082F04AtanRatio q11EdgeS001G008082F04AtanIndex q11EdgeS001G008082F04AtanSeries q11EdgeS001G008082F04AtanShifted
    q11EdgeS001G008082F04AtanIndex_exact q11EdgeS001G008082F04AtanRatio_exact q11EdgeS001G008082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F04AtanSeries.lo = N3.frac (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0ec11a5e10c249b4
  have hBridge5 : q11EdgeS001G008082F04AtanSeries.hi = N3.frac (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a82aa7080f99fad1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G008082F04AtanSeries.lo) = N3.frac (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G008082F04AtanSeries.hi) = N3.frac (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G008082F04AtanShifted.lo = N3.frac (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0f2d3aa6726a8e6
  have hBridge17 : q11EdgeS001G008082F04AtanShifted.hi = N3.frac (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d524c974c71a5cf
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G008082F04AtanSeries.lo) = q11EdgeS001G008082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G008082F04AtanSeries.hi) = q11EdgeS001G008082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G008082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_843acadc68156611 : q11EdgeS001G008082F04AtanPositive.lo = N3.frac (510657496722591433363075848021675151229556899098435550075568387998378473694330645634925495332057890273803540986028578254549078506909208231525079477143468122431016353883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_841d1ca76d70fd30 : q11EdgeS001G008082F04AtanPositive.hi = N3.frac (510657496722889444219327139752214404647376097471300487317670504673863202534047950155235420911705363251444111188041516918728155533451497110575518046021014225391504340047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G008082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G008082F04AtanPositive_exact : atanP q11EdgeS001G008082F04AtanMagnitude = q11EdgeS001G008082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G008082F04AtanMagnitude q11EdgeS001G008082F04AtanReduced q11EdgeS001G008082F04AtanShifted q11EdgeS001G008082F04AtanPositive
    q11EdgeS001G008082F04AtanReduced_exact q11EdgeS001G008082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F04AtanMagnitude = N3.frac (8640530839685047045549) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (1 : Int) * 106531378225000000000 < (8640530839685047045549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8533999461460047045548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G008082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G008082F04AtanShifted.lo = N3.frac (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0f2d3aa6726a8e6
  have hBridge24 : q11EdgeS001G008082F04AtanShifted.hi = N3.frac (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d524c974c71a5cf
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (211795605010813846097675148055184556074959406660702034824417033725132684003986024008642179462777815160024065348954661212675617032407438663905962893460698136243 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510657496722591433363075848021675151229556899098435550075568387998378473694330645634925495332057890273803540986028578254549078506909208231525079477143468122431016353883843673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082F04AtanShifted.hi) = N3.frac (510657496722591433363075848021675151229556899098435550075568387998378473694330645634925495332057890273803540986028578254549078506909208231525079477143468122431016353883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (211795604995189494603343204895472400541511252757946745776777388162522041547263632807276262314819555262085665845435152695317043519512987718135818128340063519053 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (510657496722889444219327139752214404647376097471300487317670504673863202534047950155235420911705363251444111188041516918728155533451497110575518046021014225391504340047795111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082F04AtanShifted.lo) = N3.frac (510657496722889444219327139752214404647376097471300487317670504673863202534047950155235420911705363251444111188041516918728155533451497110575518046021014225391504340047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G008082F04AtanPositive.lo = N3.frac (510657496722591433363075848021675151229556899098435550075568387998378473694330645634925495332057890273803540986028578254549078506909208231525079477143468122431016353883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_843acadc68156611
  have hBridge46 : q11EdgeS001G008082F04AtanPositive.hi = N3.frac (510657496722889444219327139752214404647376097471300487317670504673863202534047950155235420911705363251444111188041516918728155533451497110575518046021014225391504340047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_841d1ca76d70fd30
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (510657496722591433363075848021675151229556899098435550075568387998378473694330645634925495332057890273803540986028578254549078506909208231525079477143468122431016353883843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510657496722591433363075848021675151229556899098435550075568387998378473694330645634925495332057890273803540986028578254549078506909208231525079477143468122431016353883843673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G008082F04AtanShifted.hi) = q11EdgeS001G008082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (510657496722889444219327139752214404647376097471300487317670504673863202534047950155235420911705363251444111188041516918728155533451497110575518046021014225391504340047795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (510657496722889444219327139752214404647376097471300487317670504673863202534047950155235420911705363251444111188041516918728155533451497110575518046021014225391504340047795111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G008082F04AtanShifted.lo) = q11EdgeS001G008082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G008082F04AtanValue_exact : atanI q11EdgeS001G008082F04AtanArgument = q11EdgeS001G008082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G008082F04AtanArgument q11EdgeS001G008082F04AtanMagnitude q11EdgeS001G008082F04AtanPositive q11EdgeS001G008082F04AtanValue
    q11EdgeS001G008082F04AtanMagnitude_exact q11EdgeS001G008082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F04AtanArgument = N3.frac (8640530839685047045549) (106531378225000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (106531378225000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 106531378224999999999 rfl
  have hInt7 : (0 : Int) * 106531378225000000000 ≤ (8640530839685047045549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8640530839685047045549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G008082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G008082F04AtanPositive.lo = N3.frac (510657496722591433363075848021675151229556899098435550075568387998378473694330645634925495332057890273803540986028578254549078506909208231525079477143468122431016353883843673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_843acadc68156611
  have hBridge10 : q11EdgeS001G008082F04AtanPositive.hi = N3.frac (510657496722889444219327139752214404647376097471300487317670504673863202534047950155235420911705363251444111188041516918728155533451497110575518046021014225391504340047795111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_841d1ca76d70fd30
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1713553344846 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (510657496722591433363075848021675151229556899098435550075568387998378473694330645634925495332057890273803540986028578254549078506909208231525079477143468122431016353883843673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 167584460029539503706270909618132561272040139697863036689477341403441748537564062906081298660587139520622207549439950476948270402516833302593076783088039928901416527748661248 rfl
  have hInt13 : (510657496722591433363075848021675151229556899098435550075568387998378473694330645634925495332057890273803540986028578254549078506909208231525079477143468122431016353883843673 : Int) * 1099511627776 < ((1713553344846 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 160081939820864297482049379034310113864845729111047748737800124542981244482543860037734037581235866610181549531728812631074376977726294542045108828608497671098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G008082F04AtanPositive.lo) = N3.frac (1713553344846) 1099511627776 := root129_rdn_cert (1713553344846 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1713553344848 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (510657496722889444219327139752214404647376097471300487317670504673863202534047950155235420911705363251444111188041516918728155533451497110575518046021014225391504340047795111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 167584461830913018465813116655848133147332006548734757139487635844564048318505266049879312309321128061865792933055191583723625327843801531197500053962940607319828135344603135 rfl
  have hInt17 : (510657496722889444219327139752214404647376097471300487317670504673863202534047950155235420911705363251444111188041516918728155533451497110575518046021014225391504340047795111 : Int) * 1099511627776 ≤ (1713553344848 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 160081938019490782722507171996594541989553862260176028287789830101858944701602656893936023932501878068937964148113571524299022052399326313440685557733596992680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G008082F04AtanPositive.hi) = N3.frac (1713553344848) 1099511627776 := root129_rup_cert (1713553344848 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G008082F04AtanValue.lo = N3.frac (856776672423) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G008082F04AtanValue.hi = N3.frac (107097084053) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1713553344846 : Int) * 549755813888 = (856776672423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G008082F04AtanPositive.lo) = q11EdgeS001G008082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1713553344848 : Int) * 68719476736 = (107097084053 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G008082F04AtanPositive.hi) = q11EdgeS001G008082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G008082F04 : EV := ⟨⟨((902450484499 : Rat) / 137438953472), ((7219603876221 : Rat) / 1099511627776)⟩, ⟨((531067519635 : Rat) / 274877906944), ((2124270078573 : Rat) / 1099511627776)⟩, ⟨((856776672423 : Rat) / 549755813888), ((107097084053 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS001G008082F04AtU_exact : edge q11EdgeS001G008082F04U q11EdgeS001G008082Y = q11EdgeS001G008082F04 := by
  refine q11Edge082_exact q11EdgeS001G008082F04U q11EdgeS001G008082Y q11EdgeS001G008082F04LogArgument q11EdgeS001G008082F04AtanArgument q11EdgeS001G008082F04LogValue q11EdgeS001G008082F04AtanValue q11EdgeS001G008082F04
    q11EdgeS001G008082F04LogArgument_exact q11EdgeS001G008082F04AtanArgument_exact q11EdgeS001G008082F04LogValue_exact q11EdgeS001G008082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G008082F04U = N3.frac (8640530839685047045549) (1251731307114131005000) := rfl
  have hBridge5 : q11EdgeS001G008082Y = N3.frac (21306275645000000) (250346261422826201) := rfl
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
  have hInt17 : 0 < (1251731307114131005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251731307114131004999 rfl
  have hInt18 : (0 : Int) * 1251731307114131005000 ≤ (8640530839685047045549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8640530839685047045549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G008082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250346261422826201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250346261422826200 rfl
  have hInt22 : (0 : Int) * 250346261422826201 ≤ (21306275645000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21306275645000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G008082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G008082F04LogValue.lo = N3.frac (531067519635) (137438953472) := rfl
  have hBridge25 : q11EdgeS001G008082F04LogValue.hi = N3.frac (2124270078573) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (531067519635 : Int) * (274877906944 : Int) = (531067519635 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F04LogValue.lo) = N3.frac (531067519635) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2124270078573 : Int) * (1099511627776 : Int) = (2124270078573 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F04LogValue.hi) = N3.frac (2124270078573) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G008082F04AtanValue.lo = N3.frac (856776672423) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G008082F04AtanValue.hi = N3.frac (107097084053) (68719476736) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((531067519635 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (256189612691 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F04LogValue.lo) - (1 : Rat)) = N3.frac (256189612691) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (344073281755809587579815198720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8640530839685047045549 : Int) * (256189612691 : Int) * (344073281755809587579815198720000 : Int) = (2213614249263553215023312145462359 : Int) * 1251731307114131005000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS001G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F04LogValue.lo) - (1 : Rat))) = N3.frac (2213614249263553215023312145462359) (344073281755809587579815198720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2150458010973809922373844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (21306275645000000 : Int) * (856776672423 : Int) * (2150458010973809922373844992 : Int) = (285229999200786063091171875 : Int) * 250346261422826201 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G008082Y * q11EdgeS001G008082F04AtanValue.lo) = N3.frac (285229999200786063091171875) (2150458010973809922373844992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (344073281755809587579815198720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2150458010973809922373844992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (344073281755809587579815198720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2213614249263553215023312145462359 : Int) * 2150458010973809922373844992 + (285229999200786063091171875 : Int) * 344073281755809587579815198720000) * (344073281755809587579815198720000 : Int) = (2259251049135678985117899645462359 : Int) * 344073281755809587579815198720000 * 2150458010973809922373844992 := rfl
  have hBridge57 : ((q11EdgeS001G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F04AtanValue.lo)) = N3.frac (2259251049135678985117899645462359) (344073281755809587579815198720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2124270078573 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024758450797 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F04LogValue.hi) - (1 : Rat)) = N3.frac (1024758450797) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251731307114131005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8640530839685047045549 : Int) * (1024758450797 : Int) * (1376293127023238350319260794880000 : Int) = (8854456997339350377802855134352553 : Int) * 1251731307114131005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F04LogValue.hi) - (1 : Rat))) = N3.frac (8854456997339350377802855134352553) (1376293127023238350319260794880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250346261422826201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (268807251371726240296730624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (21306275645000000 : Int) * (107097084053 : Int) * (268807251371726240296730624 : Int) = (35653749900139871706015625 : Int) * 250346261422826201 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS001G008082Y * q11EdgeS001G008082F04AtanValue.hi) = N3.frac (35653749900139871706015625) (268807251371726240296730624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1376293127023238350319260794880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (268807251371726240296730624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (80958419236661079430544752640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((8854456997339350377802855134352553 : Int) * 268807251371726240296730624 + (35653749900139871706015625 : Int) * 1376293127023238350319260794880000) * (80958419236661079430544752640000 : Int) = (531588482166356854172803243197209 : Int) * 1376293127023238350319260794880000 * 268807251371726240296730624 := rfl
  have hBridge77 : ((q11EdgeS001G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F04AtanValue.hi)) = N3.frac (531588482166356854172803243197209) (80958419236661079430544752640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (344073281755809587579815198720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7219603875992 : Int) * 344073281755809587579815198720000 ≤ (2259251049135678985117899645462359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 275761050828727114547919096643584 rfl
  have hInt80 : (2259251049135678985117899645462359 : Int) * 1099511627776 < ((7219603875992 : Int)+1) * 344073281755809587579815198720000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68312230927082473031896102076415 rfl
  have hBridge81 : (rdn ((q11EdgeS001G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F04AtanValue.lo))) = N3.frac (7219603875992) 1099511627776 := root129_rdn_cert (7219603875992 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (80958419236661079430544752640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7219603876221 : Int)-1) * 80958419236661079430544752640000 < (531588482166356854172803243197209 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62028968063345490810187949277183 rfl
  have hInt84 : (531588482166356854172803243197209 : Int) * 1099511627776 ≤ (7219603876221 : Int) * 80958419236661079430544752640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18929451173315588620356803362816 rfl
  have hBridge85 : (rup ((q11EdgeS001G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F04AtanValue.hi))) = N3.frac (7219603876221) 1099511627776 := root129_rup_cert (7219603876221 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G008082F04.g.lo = N3.frac (902450484499) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7219603875992 : Int) * 137438953472 = (902450484499 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F04AtanValue.lo))) = q11EdgeS001G008082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G008082F04.g.hi = N3.frac (7219603876221) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7219603876221 : Int) * 1099511627776 = (7219603876221 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G008082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G008082Y * q11EdgeS001G008082F04AtanValue.hi))) = q11EdgeS001G008082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G008082F04.l.lo = N3.frac (531067519635) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (531067519635 : Int) * 274877906944 = (531067519635 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F04LogValue.lo) = q11EdgeS001G008082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G008082F04.l.hi = N3.frac (2124270078573) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2124270078573 : Int) * 1099511627776 = (2124270078573 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G008082F04LogValue.hi) = q11EdgeS001G008082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G008082F04.a.lo = N3.frac (856776672423) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (856776672423 : Int) * 549755813888 = (856776672423 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G008082F04AtanValue.lo = q11EdgeS001G008082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G008082F04.a.hi = N3.frac (107097084053) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (107097084053 : Int) * 68719476736 = (107097084053 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS001G008082F04AtanValue.hi = q11EdgeS001G008082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G008082F04_exact : edge (q11EdgeS001G008082X + frequencyEdge 4) q11EdgeS001G008082Y = q11EdgeS001G008082F04 := by
  rw [q11EdgeS001G008082F04U_exact]
  exact q11EdgeS001G008082F04AtU_exact

end Li2Lean.P0.Q11Data
end
