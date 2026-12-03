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
def q11EdgeS001G037082P07U : Rat := ((12469567115944791667 : Rat) / 9800211542546430625)
def q11EdgeS001G037082P07LogArgument : Rat := ((157261347103658514512209256766532638889 : Rat) / 96044146278660289200353133927937890625)
def q11EdgeS001G037082P07AtanArgument : Rat := ((12469567115944791667 : Rat) / 1330880552343750000)
theorem q11EdgeS001G037082P07U_exact : q11EdgeS001G037082X - pinnedEdge 7 = q11EdgeS001G037082P07U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9800211542546430625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 32 - (36 : Int) * 78401692340371445000) * (9800211542546430625 : Int) = (12469567115944791667 : Int) * 78401692340371445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G037082X - pinnedEdge 7) = N3.frac (12469567115944791667) (9800211542546430625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082P07U = N3.frac (12469567115944791667) (9800211542546430625) := rfl
  have hInt9 : (9800211542546430625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9800211542546430625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (12469567115944791667 : Int) * 9800211542546430625 = (12469567115944791667 : Int) * 9800211542546430625 := rfl
  have hBridge12 : (q11EdgeS001G037082X - pinnedEdge 7) = q11EdgeS001G037082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082P07LogArgument_exact : q11EdgeS001G037082P07U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082P07LogArgument := by
  have hBridge1 : q11EdgeS001G037082P07U = N3.frac (12469567115944791667) (9800211542546430625) := rfl
  have hInt2 : (9800211542546430625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (9800211542546430625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (96044146278660289200353133927937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12469567115944791667 : Int) * (12469567115944791667 : Int) * (96044146278660289200353133927937890625 : Int) = (155490104059051709428591092704032638889 : Int) * 9800211542546430625 * 9800211542546430625 := rfl
  have hBridge6 : (q11EdgeS001G037082P07U * q11EdgeS001G037082P07U) = N3.frac (155490104059051709428591092704032638889) (96044146278660289200353133927937890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07U ^ 2) = (q11EdgeS001G037082P07U * q11EdgeS001G037082P07U) := pow_two q11EdgeS001G037082P07U
  have hBridge8 : (q11EdgeS001G037082P07U ^ 2) = N3.frac (155490104059051709428591092704032638889) (96044146278660289200353133927937890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt10 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129408883750000 : Int) * (2129408883750000 : Int) * (245873014473370340352904022855521 : Int) = (4534382194193421014062500000000 : Int) * 15680338468074289 * 15680338468074289 := rfl
  have hBridge14 : (q11EdgeS001G037082Y * q11EdgeS001G037082Y) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G037082Y ^ 2) = (q11EdgeS001G037082Y * q11EdgeS001G037082Y) := pow_two q11EdgeS001G037082Y
  have hBridge16 : (q11EdgeS001G037082Y ^ 2) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := hBridge15.trans hBridge14
  have hInt17 : (96044146278660289200353133927937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96044146278660289200353133927937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((155490104059051709428591092704032638889 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 96044146278660289200353133927937890625) * (96044146278660289200353133927937890625 : Int) = (157261347103658514512209256766532638889 : Int) * 96044146278660289200353133927937890625 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082P07U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (157261347103658514512209256766532638889) (96044146278660289200353133927937890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082P07LogArgument = N3.frac (157261347103658514512209256766532638889) (96044146278660289200353133927937890625) := rfl
  have hInt23 : (96044146278660289200353133927937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (96044146278660289200353133927937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157261347103658514512209256766532638889 : Int) * 96044146278660289200353133927937890625 = (157261347103658514512209256766532638889 : Int) * 96044146278660289200353133927937890625 := rfl
  have hBridge26 : ((q11EdgeS001G037082P07U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082P07AtanArgument_exact : q11EdgeS001G037082P07U / q11EdgeS001G037082Y = q11EdgeS001G037082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G037082P07U = N3.frac (12469567115944791667) (9800211542546430625) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (9800211542546430625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1330880552343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12469567115944791667 : Int) * 15680338468074289 * (1330880552343750000 : Int) = (12469567115944791667 : Int) * 9800211542546430625 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082P07U / q11EdgeS001G037082Y) = N3.frac (12469567115944791667) (1330880552343750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082P07AtanArgument = N3.frac (12469567115944791667) (1330880552343750000) := rfl
  have hInt10 : (1330880552343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1330880552343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12469567115944791667 : Int) * 1330880552343750000 = (12469567115944791667 : Int) * 1330880552343750000 := rfl
  have hBridge13 : (q11EdgeS001G037082P07U / q11EdgeS001G037082Y) = q11EdgeS001G037082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082P07LogK : Int := 1
def q11EdgeS001G037082P07LogDown : Rat := ((900162510885 : Rat) / 1099511627776)
def q11EdgeS001G037082P07LogUp : Rat := ((450081255443 : Rat) / 549755813888)
def q11EdgeS001G037082P07LogY : Rat := ((-199349116891 : Rat) / 1999674138661)
theorem q11EdgeS001G037082P07LogK_exact : logRed q11EdgeS001G037082P07LogArgument = q11EdgeS001G037082P07LogK := by
  have hBridge1 : q11EdgeS001G037082P07LogArgument = N3.frac (157261347103658514512209256766532638889) (96044146278660289200353133927937890625) := rfl
  have hInt2 : (96044146278660289200353133927937890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (42146352325791627741160003683914453134 : Int) * 157261347103658514512209256766532638889 + (-69009850147754946920458008636224072061 : Int) * 96044146278660289200353133927937890625 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082P07LogArgument.num = (157261347103658514512209256766532638889 : Int) ∧ q11EdgeS001G037082P07LogArgument.den = (96044146278660289200353133927937890625 : Nat) := N3.canonical hInt2 (42146352325791627741160003683914453134) (-69009850147754946920458008636224072061) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 157261347103658514512209256766532638889 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (157261347103658514512209256766532638889 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 157261347103658514512209256766532638889 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 96044146278660289200353133927937890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (96044146278660289200353133927937890625 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 96044146278660289200353133927937890625 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (96044146278660289200353133927937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (96044146278660289200353133927937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157261347103658514512209256766532638889 : Int) * 1 * (96044146278660289200353133927937890625 : Int) = (157261347103658514512209256766532638889 : Int) * 96044146278660289200353133927937890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082P07LogArgument / pow2z (0 : Int)) = N3.frac (157261347103658514512209256766532638889) (96044146278660289200353133927937890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (96044146278660289200353133927937890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96044146278660289200353133927937890624 rfl
  have hInt41 : (4 : Int) * 96044146278660289200353133927937890625 < (157261347103658514512209256766532638889 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87607456196334386735215234587846354166 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G037082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (126 : Int) - 126 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G037082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 157261347103658514512209256766532638889 : Int) - (Nat.log2 96044146278660289200353133927937890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G037082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G037082P07LogDown_exact : rdn (q11EdgeS001G037082P07LogArgument / pow2z q11EdgeS001G037082P07LogK) = q11EdgeS001G037082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G037082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P07LogArgument = N3.frac (157261347103658514512209256766532638889) (96044146278660289200353133927937890625) := rfl
  have hInt10 : (96044146278660289200353133927937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192088292557320578400706267855875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157261347103658514512209256766532638889 : Int) * 1 * (192088292557320578400706267855875781250 : Int) = (157261347103658514512209256766532638889 : Int) * 96044146278660289200353133927937890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P07LogArgument / pow2z q11EdgeS001G037082P07LogK) = N3.frac (157261347103658514512209256766532638889) (192088292557320578400706267855875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192088292557320578400706267855875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900162510885 : Int) * 192088292557320578400706267855875781250 ≤ (157261347103658514512209256766532638889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 179966655101066802802935633616186274614 rfl
  have hInt18 : (157261347103658514512209256766532638889 : Int) * 1099511627776 < ((900162510885 : Int)+1) * 192088292557320578400706267855875781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12121637456253775597770634239689506635 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082P07LogArgument / pow2z q11EdgeS001G037082P07LogK)) = N3.frac (900162510885) 1099511627776 := root129_rdn_cert (900162510885 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P07LogDown = N3.frac (900162510885) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900162510885 : Int) * 1099511627776 = (900162510885 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082P07LogArgument / pow2z q11EdgeS001G037082P07LogK)) = q11EdgeS001G037082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P07LogUp_exact : rup (q11EdgeS001G037082P07LogArgument / pow2z q11EdgeS001G037082P07LogK) = q11EdgeS001G037082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G037082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P07LogArgument = N3.frac (157261347103658514512209256766532638889) (96044146278660289200353133927937890625) := rfl
  have hInt10 : (96044146278660289200353133927937890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (192088292557320578400706267855875781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157261347103658514512209256766532638889 : Int) * 1 * (192088292557320578400706267855875781250 : Int) = (157261347103658514512209256766532638889 : Int) * 96044146278660289200353133927937890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P07LogArgument / pow2z q11EdgeS001G037082P07LogK) = N3.frac (157261347103658514512209256766532638889) (192088292557320578400706267855875781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (192088292557320578400706267855875781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900162510886 : Int)-1) * 192088292557320578400706267855875781250 < (157261347103658514512209256766532638889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 179966655101066802802935633616186274613 rfl
  have hInt18 : (157261347103658514512209256766532638889 : Int) * 1099511627776 ≤ (900162510886 : Int) * 192088292557320578400706267855875781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12121637456253775597770634239689506636 rfl
  have hBridge19 : (rup (q11EdgeS001G037082P07LogArgument / pow2z q11EdgeS001G037082P07LogK)) = N3.frac (900162510886) 1099511627776 := root129_rup_cert (900162510886 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P07LogUp = N3.frac (450081255443) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900162510886 : Int) * 549755813888 = (450081255443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082P07LogArgument / pow2z q11EdgeS001G037082P07LogK)) = q11EdgeS001G037082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P07LogY_exact : logCoordinate q11EdgeS001G037082P07LogDown = q11EdgeS001G037082P07LogY := by
  have hBridge1 : q11EdgeS001G037082P07LogDown = N3.frac (900162510885) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((900162510885 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-199349116891 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082P07LogDown - (1 : Rat)) = N3.frac (-199349116891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((900162510885 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1999674138661 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082P07LogDown + (1 : Rat)) = N3.frac (1999674138661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-199349116891 : Int) * 1099511627776 * (1999674138661 : Int) = (-199349116891 : Int) * 1099511627776 * (1999674138661 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082P07LogDown - (1 : Rat)) / (q11EdgeS001G037082P07LogDown + (1 : Rat))) = N3.frac (-199349116891) (1999674138661) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082P07LogDown = ((q11EdgeS001G037082P07LogDown - (1 : Rat)) / (q11EdgeS001G037082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082P07LogDown = N3.frac (-199349116891) (1999674138661) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hInt23 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-199349116891 : Int) * 1999674138661 = (-199349116891 : Int) * 1999674138661 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082P07LogDown = q11EdgeS001G037082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082P07LogH0 : Rat := ((3554188708811559013635457211446824925670364257313348620852097870334375520005881069484704686144713862096048530493581397412480268 : Rat) / 3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465)
def q11EdgeS001G037082P07LogH1 : Rat := ((297068243345560075441520705955271319872372682084223249975965150281233682358527712531590935326023903363 : Rat) / 885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665)
def q11EdgeS001G037082P07LogH2 : Rat := ((44625647192087675977041081392882109138535514368627801197013335143220981647968 : Rat) / 221543299253164345108903459640343480617557460042894323467348163604813421854865)
def q11EdgeS001G037082P07LogH3 : Rat := ((1595303371244943352503866869305015655571240340506879 : Rat) / 11080775464833614536457370996972075336422332337063013)
def q11EdgeS001G037082P07LogH4 : Rat := ((44343323902772729037155060 : Rat) / 395870969422131613232419179)
def q11EdgeS001G037082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P07LogP1 : Rat := ((39740070405221581505881 : Rat) / 3998696660829612254872921)
def q11EdgeS001G037082P07LogP2 : Rat := ((1579273195811968193313362821467358491637586161 : Rat) / 15989574985329891105999092347723052433509859072241)
def q11EdgeS001G037082P07LogP3 : Rat := ((62760427990646904876819204047219121715953134031057994292254265712841 : Rat) / 63937460101923331921761460213663342169569252537631839384516064532413685961)
def q11EdgeS001G037082P07LogP4 : Rat := ((2494103827010147231444036625458506203496404580894845273992095923788800055581402214698717921 : Rat) / 255666508211487387377622969013532186180558226266565776573363374550463535653855911898252453256762081)
def q11EdgeS001G037082P07LogP5 : Rat := ((99115861683315838908814318858530544602722788595777182644431313923202093218557361348067719645485718394655221593401 : Rat) / 1022332812671241257911845349083095369845246949520702931018381076954392791244917771863366291542254848586855920509486586508601)
def q11EdgeS001G037082P07LogP6 : Rat := ((3938871321569175493976401437628876965972084868570022676372092418022600615866817154304096167601286798934214534768198829259870541872291281 : Rat) / 4087998804285037926017058573938941461311563230964867057434588201713860590609707423146837974833130667399799237000436411457150732375888006578328493521)
theorem q11EdgeS001G037082P07LogH6_exact : hsum (q11EdgeS001G037082P07LogY ^ 2) 6 0 = q11EdgeS001G037082P07LogH6 := by
  have hBridge1 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hInt2 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199349116891 : Int) * (-199349116891 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1999674138661 * 1999674138661 := rfl
  have hBridge6 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07LogY ^ 2) = (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) := pow_two q11EdgeS001G037082P07LogY
  have hBridge8 : (q11EdgeS001G037082P07LogY ^ 2) = N3.frac (39740070405221581505881) (3998696660829612254872921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082P07LogH5_exact : hsum (q11EdgeS001G037082P07LogY ^ 2) 5 1 = q11EdgeS001G037082P07LogH5 := by
  have hBridge1 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hInt2 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199349116891 : Int) * (-199349116891 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1999674138661 * 1999674138661 := rfl
  have hBridge6 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07LogY ^ 2) = (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) := pow_two q11EdgeS001G037082P07LogY
  have hBridge8 : (q11EdgeS001G037082P07LogY ^ 2) = N3.frac (39740070405221581505881) (3998696660829612254872921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39740070405221581505881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3998696660829612254872921 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH6)) = q11EdgeS001G037082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P07LogY ^ 2) 5 0 q11EdgeS001G037082P07LogH6 q11EdgeS001G037082P07LogH5 q11EdgeS001G037082P07LogH6_exact hBridge32
theorem q11EdgeS001G037082P07LogH4_exact : hsum (q11EdgeS001G037082P07LogY ^ 2) 4 2 = q11EdgeS001G037082P07LogH4 := by
  have hBridge1 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hInt2 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199349116891 : Int) * (-199349116891 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1999674138661 * 1999674138661 := rfl
  have hBridge6 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07LogY ^ 2) = (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) := pow_two q11EdgeS001G037082P07LogY
  have hBridge8 : (q11EdgeS001G037082P07LogY ^ 2) = N3.frac (39740070405221581505881) (3998696660829612254872921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P07LogH4 = N3.frac (44343323902772729037155060) (395870969422131613232419179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (43985663269125734803602131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39740070405221581505881 : Int) * (1 : Int) * (43985663269125734803602131 : Int) = (39740070405221581505881 : Int) * 3998696660829612254872921 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH5) = N3.frac (39740070405221581505881) (43985663269125734803602131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43985663269125734803602131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (395870969422131613232419179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 43985663269125734803602131 + (39740070405221581505881 : Int) * 9) * (395870969422131613232419179 : Int) = (44343323902772729037155060 : Int) * 9 * 43985663269125734803602131 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH5)) = N3.frac (44343323902772729037155060) (395870969422131613232419179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (395870969422131613232419179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (395870969422131613232419179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44343323902772729037155060 : Int) * 395870969422131613232419179 = (44343323902772729037155060 : Int) * 395870969422131613232419179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH5)) = q11EdgeS001G037082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P07LogY ^ 2) 4 1 q11EdgeS001G037082P07LogH5 q11EdgeS001G037082P07LogH4 q11EdgeS001G037082P07LogH5_exact hBridge32
theorem q11EdgeS001G037082P07LogH3_exact : hsum (q11EdgeS001G037082P07LogY ^ 2) 3 3 = q11EdgeS001G037082P07LogH3 := by
  have hBridge1 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hInt2 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199349116891 : Int) * (-199349116891 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1999674138661 * 1999674138661 := rfl
  have hBridge6 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07LogY ^ 2) = (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) := pow_two q11EdgeS001G037082P07LogY
  have hBridge8 : (q11EdgeS001G037082P07LogY ^ 2) = N3.frac (39740070405221581505881) (3998696660829612254872921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P07LogH3 = N3.frac (1595303371244943352503866869305015655571240340506879) (11080775464833614536457370996972075336422332337063013) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P07LogH4 = N3.frac (44343323902772729037155060) (395870969422131613232419179) := rfl
  have hInt19 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (395870969422131613232419179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1582967923547659219493910142424582190917476048151859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39740070405221581505881 : Int) * (44343323902772729037155060 : Int) * (1582967923547659219493910142424582190917476048151859 : Int) = (1762206813897733287136675268633352093394898907860 : Int) * 3998696660829612254872921 * 395870969422131613232419179 := rfl
  have hBridge23 : ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH4) = N3.frac (1762206813897733287136675268633352093394898907860) (1582967923547659219493910142424582190917476048151859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1582967923547659219493910142424582190917476048151859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11080775464833614536457370996972075336422332337063013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1582967923547659219493910142424582190917476048151859 + (1762206813897733287136675268633352093394898907860 : Int) * 7) * (11080775464833614536457370996972075336422332337063013 : Int) = (1595303371244943352503866869305015655571240340506879 : Int) * 7 * 1582967923547659219493910142424582190917476048151859 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH4)) = N3.frac (1595303371244943352503866869305015655571240340506879) (11080775464833614536457370996972075336422332337063013) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11080775464833614536457370996972075336422332337063013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11080775464833614536457370996972075336422332337063013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1595303371244943352503866869305015655571240340506879 : Int) * 11080775464833614536457370996972075336422332337063013 = (1595303371244943352503866869305015655571240340506879 : Int) * 11080775464833614536457370996972075336422332337063013 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH4)) = q11EdgeS001G037082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P07LogY ^ 2) 3 2 q11EdgeS001G037082P07LogH4 q11EdgeS001G037082P07LogH3 q11EdgeS001G037082P07LogH4_exact hBridge32
theorem q11EdgeS001G037082P07LogH2_exact : hsum (q11EdgeS001G037082P07LogY ^ 2) 2 4 = q11EdgeS001G037082P07LogH2 := by
  have hBridge1 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hInt2 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199349116891 : Int) * (-199349116891 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1999674138661 * 1999674138661 := rfl
  have hBridge6 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07LogY ^ 2) = (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) := pow_two q11EdgeS001G037082P07LogY
  have hBridge8 : (q11EdgeS001G037082P07LogY ^ 2) = N3.frac (39740070405221581505881) (3998696660829612254872921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P07LogH2 = N3.frac (44625647192087675977041081392882109138535514368627801197013335143220981647968) (221543299253164345108903459640343480617557460042894323467348163604813421854865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P07LogH3 = N3.frac (1595303371244943352503866869305015655571240340506879) (11080775464833614536457370996972075336422332337063013) := rfl
  have hInt19 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11080775464833614536457370996972075336422332337063013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (44308659850632869021780691928068696123511492008578864693469632720962684370973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39740070405221581505881 : Int) * (1595303371244943352503866869305015655571240340506879 : Int) * (44308659850632869021780691928068696123511492008578864693469632720962684370973 : Int) = (63397468290961391052077892962682603004804472009787300708740484451659455399 : Int) * 3998696660829612254872921 * 11080775464833614536457370996972075336422332337063013 := rfl
  have hBridge23 : ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH3) = N3.frac (63397468290961391052077892962682603004804472009787300708740484451659455399) (44308659850632869021780691928068696123511492008578864693469632720962684370973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44308659850632869021780691928068696123511492008578864693469632720962684370973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (221543299253164345108903459640343480617557460042894323467348163604813421854865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 44308659850632869021780691928068696123511492008578864693469632720962684370973 + (63397468290961391052077892962682603004804472009787300708740484451659455399 : Int) * 5) * (221543299253164345108903459640343480617557460042894323467348163604813421854865 : Int) = (44625647192087675977041081392882109138535514368627801197013335143220981647968 : Int) * 5 * 44308659850632869021780691928068696123511492008578864693469632720962684370973 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH3)) = N3.frac (44625647192087675977041081392882109138535514368627801197013335143220981647968) (221543299253164345108903459640343480617557460042894323467348163604813421854865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (221543299253164345108903459640343480617557460042894323467348163604813421854865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (221543299253164345108903459640343480617557460042894323467348163604813421854865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44625647192087675977041081392882109138535514368627801197013335143220981647968 : Int) * 221543299253164345108903459640343480617557460042894323467348163604813421854865 = (44625647192087675977041081392882109138535514368627801197013335143220981647968 : Int) * 221543299253164345108903459640343480617557460042894323467348163604813421854865 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH3)) = q11EdgeS001G037082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P07LogY ^ 2) 2 3 q11EdgeS001G037082P07LogH3 q11EdgeS001G037082P07LogH2 q11EdgeS001G037082P07LogH3_exact hBridge32
theorem q11EdgeS001G037082P07LogH1_exact : hsum (q11EdgeS001G037082P07LogY ^ 2) 1 5 = q11EdgeS001G037082P07LogH1 := by
  have hBridge1 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hInt2 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199349116891 : Int) * (-199349116891 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1999674138661 * 1999674138661 := rfl
  have hBridge6 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07LogY ^ 2) = (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) := pow_two q11EdgeS001G037082P07LogY
  have hBridge8 : (q11EdgeS001G037082P07LogY ^ 2) = N3.frac (39740070405221581505881) (3998696660829612254872921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P07LogH1 = N3.frac (297068243345560075441520705955271319872372682084223249975965150281233682358527712531590935326023903363) (885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P07LogH2 = N3.frac (44625647192087675977041081392882109138535514368627801197013335143220981647968) (221543299253164345108903459640343480617557460042894323467348163604813421854865) := rfl
  have hInt19 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (221543299253164345108903459640343480617557460042894323467348163604813421854865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39740070405221581505881 : Int) * (44625647192087675977041081392882109138535514368627801197013335143220981647968 : Int) * (885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665 : Int) = (1773426361292143020366176744641644833827930746339778033730452675448298678324134289109351814463699808 : Int) * 3998696660829612254872921 * 221543299253164345108903459640343480617557460042894323467348163604813421854865 := rfl
  have hBridge23 : ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH2) = N3.frac (1773426361292143020366176744641644833827930746339778033730452675448298678324134289109351814463699808) (885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665 + (1773426361292143020366176744641644833827930746339778033730452675448298678324134289109351814463699808 : Int) * 3) * (885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665 : Int) = (297068243345560075441520705955271319872372682084223249975965150281233682358527712531590935326023903363 : Int) * 3 * 885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH2)) = N3.frac (297068243345560075441520705955271319872372682084223249975965150281233682358527712531590935326023903363) (885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (297068243345560075441520705955271319872372682084223249975965150281233682358527712531590935326023903363 : Int) * 885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665 = (297068243345560075441520705955271319872372682084223249975965150281233682358527712531590935326023903363 : Int) * 885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH2)) = q11EdgeS001G037082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P07LogY ^ 2) 1 4 q11EdgeS001G037082P07LogH2 q11EdgeS001G037082P07LogH1 q11EdgeS001G037082P07LogH2_exact hBridge32
theorem q11EdgeS001G037082P07LogH0_exact : hsum (q11EdgeS001G037082P07LogY ^ 2) 0 6 = q11EdgeS001G037082P07LogH0 := by
  have hBridge1 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hInt2 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199349116891 : Int) * (-199349116891 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1999674138661 * 1999674138661 := rfl
  have hBridge6 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07LogY ^ 2) = (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) := pow_two q11EdgeS001G037082P07LogY
  have hBridge8 : (q11EdgeS001G037082P07LogY ^ 2) = N3.frac (39740070405221581505881) (3998696660829612254872921) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P07LogH0 = N3.frac (3554188708811559013635457211446824925670364257313348620852097870334375520005881069484704686144713862096048530493581397412480268) (3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P07LogH1 = N3.frac (297068243345560075441520705955271319872372682084223249975965150281233682358527712531590935326023903363) (885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665) := rfl
  have hInt19 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39740070405221581505881 : Int) * (297068243345560075441520705955271319872372682084223249975965150281233682358527712531590935326023903363 : Int) * (3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465 : Int) = (11805512905708054970913076873899469156583577224112964873407438687404498342240989978140485950800811742592765928210375160177803 : Int) * 3998696660829612254872921 * 885884450952803797263463587631889025115634254013650415826704092817356151040610734727444750534680610665 := rfl
  have hBridge23 : ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH1) = N3.frac (11805512905708054970913076873899469156583577224112964873407438687404498342240989978140485950800811742592765928210375160177803) (3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465 + (11805512905708054970913076873899469156583577224112964873407438687404498342240989978140485950800811742592765928210375160177803 : Int) * 1) * (3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465 : Int) = (3554188708811559013635457211446824925670364257313348620852097870334375520005881069484704686144713862096048530493581397412480268 : Int) * 1 * 3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH1)) = N3.frac (3554188708811559013635457211446824925670364257313348620852097870334375520005881069484704686144713862096048530493581397412480268) (3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3554188708811559013635457211446824925670364257313348620852097870334375520005881069484704686144713862096048530493581397412480268 : Int) * 3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465 = (3554188708811559013635457211446824925670364257313348620852097870334375520005881069484704686144713862096048530493581397412480268 : Int) * 3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P07LogY ^ 2) * q11EdgeS001G037082P07LogH1)) = q11EdgeS001G037082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P07LogY ^ 2) 0 5 q11EdgeS001G037082P07LogH1 q11EdgeS001G037082P07LogH0 q11EdgeS001G037082P07LogH1_exact hBridge32
theorem q11EdgeS001G037082P07LogP0_exact : (q11EdgeS001G037082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P07LogP0 := by
  have hBridge1 : q11EdgeS001G037082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082P07LogP1_exact : (q11EdgeS001G037082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P07LogP1 := by
  have hBridge1 : q11EdgeS001G037082P07LogP1 = N3.frac (39740070405221581505881) (3998696660829612254872921) := rfl
  have hBridge2 : q11EdgeS001G037082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hInt4 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199349116891 : Int) * (-199349116891 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1999674138661 * 1999674138661 := rfl
  have hBridge8 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P07LogY ^ 2) = (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) := pow_two q11EdgeS001G037082P07LogY
  have hBridge10 : (q11EdgeS001G037082P07LogY ^ 2) = N3.frac (39740070405221581505881) (3998696660829612254872921) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39740070405221581505881 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1 * 3998696660829612254872921 := rfl
  have hBridge15 : (q11EdgeS001G037082P07LogP0 * (q11EdgeS001G037082P07LogY ^ 2)) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39740070405221581505881 : Int) * 3998696660829612254872921 = (39740070405221581505881 : Int) * 3998696660829612254872921 := rfl
  have hBridge19 : (q11EdgeS001G037082P07LogP0 * (q11EdgeS001G037082P07LogY ^ 2)) = q11EdgeS001G037082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P07LogY ^ 2) 0 q11EdgeS001G037082P07LogP0 q11EdgeS001G037082P07LogP1 q11EdgeS001G037082P07LogP0_exact hBridge19
theorem q11EdgeS001G037082P07LogP2_exact : (q11EdgeS001G037082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P07LogP2 := by
  have hBridge1 : q11EdgeS001G037082P07LogP2 = N3.frac (1579273195811968193313362821467358491637586161) (15989574985329891105999092347723052433509859072241) := rfl
  have hBridge2 : q11EdgeS001G037082P07LogP1 = N3.frac (39740070405221581505881) (3998696660829612254872921) := rfl
  have hBridge3 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hInt4 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199349116891 : Int) * (-199349116891 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1999674138661 * 1999674138661 := rfl
  have hBridge8 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P07LogY ^ 2) = (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) := pow_two q11EdgeS001G037082P07LogY
  have hBridge10 : (q11EdgeS001G037082P07LogY ^ 2) = N3.frac (39740070405221581505881) (3998696660829612254872921) := hBridge9.trans hBridge8
  have hInt11 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15989574985329891105999092347723052433509859072241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39740070405221581505881 : Int) * (39740070405221581505881 : Int) * (15989574985329891105999092347723052433509859072241 : Int) = (1579273195811968193313362821467358491637586161 : Int) * 3998696660829612254872921 * 3998696660829612254872921 := rfl
  have hBridge15 : (q11EdgeS001G037082P07LogP1 * (q11EdgeS001G037082P07LogY ^ 2)) = N3.frac (1579273195811968193313362821467358491637586161) (15989574985329891105999092347723052433509859072241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15989574985329891105999092347723052433509859072241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15989574985329891105999092347723052433509859072241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1579273195811968193313362821467358491637586161 : Int) * 15989574985329891105999092347723052433509859072241 = (1579273195811968193313362821467358491637586161 : Int) * 15989574985329891105999092347723052433509859072241 := rfl
  have hBridge19 : (q11EdgeS001G037082P07LogP1 * (q11EdgeS001G037082P07LogY ^ 2)) = q11EdgeS001G037082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P07LogY ^ 2) 1 q11EdgeS001G037082P07LogP1 q11EdgeS001G037082P07LogP2 q11EdgeS001G037082P07LogP1_exact hBridge19
theorem q11EdgeS001G037082P07LogP3_exact : (q11EdgeS001G037082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P07LogP3 := by
  have hBridge1 : q11EdgeS001G037082P07LogP3 = N3.frac (62760427990646904876819204047219121715953134031057994292254265712841) (63937460101923331921761460213663342169569252537631839384516064532413685961) := rfl
  have hBridge2 : q11EdgeS001G037082P07LogP2 = N3.frac (1579273195811968193313362821467358491637586161) (15989574985329891105999092347723052433509859072241) := rfl
  have hBridge3 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hInt4 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199349116891 : Int) * (-199349116891 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1999674138661 * 1999674138661 := rfl
  have hBridge8 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P07LogY ^ 2) = (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) := pow_two q11EdgeS001G037082P07LogY
  have hBridge10 : (q11EdgeS001G037082P07LogY ^ 2) = N3.frac (39740070405221581505881) (3998696660829612254872921) := hBridge9.trans hBridge8
  have hInt11 : (15989574985329891105999092347723052433509859072241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63937460101923331921761460213663342169569252537631839384516064532413685961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1579273195811968193313362821467358491637586161 : Int) * (39740070405221581505881 : Int) * (63937460101923331921761460213663342169569252537631839384516064532413685961 : Int) = (62760427990646904876819204047219121715953134031057994292254265712841 : Int) * 15989574985329891105999092347723052433509859072241 * 3998696660829612254872921 := rfl
  have hBridge15 : (q11EdgeS001G037082P07LogP2 * (q11EdgeS001G037082P07LogY ^ 2)) = N3.frac (62760427990646904876819204047219121715953134031057994292254265712841) (63937460101923331921761460213663342169569252537631839384516064532413685961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63937460101923331921761460213663342169569252537631839384516064532413685961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63937460101923331921761460213663342169569252537631839384516064532413685961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62760427990646904876819204047219121715953134031057994292254265712841 : Int) * 63937460101923331921761460213663342169569252537631839384516064532413685961 = (62760427990646904876819204047219121715953134031057994292254265712841 : Int) * 63937460101923331921761460213663342169569252537631839384516064532413685961 := rfl
  have hBridge19 : (q11EdgeS001G037082P07LogP2 * (q11EdgeS001G037082P07LogY ^ 2)) = q11EdgeS001G037082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P07LogY ^ 2) 2 q11EdgeS001G037082P07LogP2 q11EdgeS001G037082P07LogP3 q11EdgeS001G037082P07LogP2_exact hBridge19
theorem q11EdgeS001G037082P07LogP4_exact : (q11EdgeS001G037082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P07LogP4 := by
  have hBridge1 : q11EdgeS001G037082P07LogP4 = N3.frac (2494103827010147231444036625458506203496404580894845273992095923788800055581402214698717921) (255666508211487387377622969013532186180558226266565776573363374550463535653855911898252453256762081) := rfl
  have hBridge2 : q11EdgeS001G037082P07LogP3 = N3.frac (62760427990646904876819204047219121715953134031057994292254265712841) (63937460101923331921761460213663342169569252537631839384516064532413685961) := rfl
  have hBridge3 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hInt4 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199349116891 : Int) * (-199349116891 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1999674138661 * 1999674138661 := rfl
  have hBridge8 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P07LogY ^ 2) = (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) := pow_two q11EdgeS001G037082P07LogY
  have hBridge10 : (q11EdgeS001G037082P07LogY ^ 2) = N3.frac (39740070405221581505881) (3998696660829612254872921) := hBridge9.trans hBridge8
  have hInt11 : (63937460101923331921761460213663342169569252537631839384516064532413685961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (255666508211487387377622969013532186180558226266565776573363374550463535653855911898252453256762081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62760427990646904876819204047219121715953134031057994292254265712841 : Int) * (39740070405221581505881 : Int) * (255666508211487387377622969013532186180558226266565776573363374550463535653855911898252453256762081 : Int) = (2494103827010147231444036625458506203496404580894845273992095923788800055581402214698717921 : Int) * 63937460101923331921761460213663342169569252537631839384516064532413685961 * 3998696660829612254872921 := rfl
  have hBridge15 : (q11EdgeS001G037082P07LogP3 * (q11EdgeS001G037082P07LogY ^ 2)) = N3.frac (2494103827010147231444036625458506203496404580894845273992095923788800055581402214698717921) (255666508211487387377622969013532186180558226266565776573363374550463535653855911898252453256762081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (255666508211487387377622969013532186180558226266565776573363374550463535653855911898252453256762081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (255666508211487387377622969013532186180558226266565776573363374550463535653855911898252453256762081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2494103827010147231444036625458506203496404580894845273992095923788800055581402214698717921 : Int) * 255666508211487387377622969013532186180558226266565776573363374550463535653855911898252453256762081 = (2494103827010147231444036625458506203496404580894845273992095923788800055581402214698717921 : Int) * 255666508211487387377622969013532186180558226266565776573363374550463535653855911898252453256762081 := rfl
  have hBridge19 : (q11EdgeS001G037082P07LogP3 * (q11EdgeS001G037082P07LogY ^ 2)) = q11EdgeS001G037082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P07LogY ^ 2) 3 q11EdgeS001G037082P07LogP3 q11EdgeS001G037082P07LogP4 q11EdgeS001G037082P07LogP3_exact hBridge19
theorem q11EdgeS001G037082P07LogP5_exact : (q11EdgeS001G037082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P07LogP5 := by
  have hBridge1 : q11EdgeS001G037082P07LogP5 = N3.frac (99115861683315838908814318858530544602722788595777182644431313923202093218557361348067719645485718394655221593401) (1022332812671241257911845349083095369845246949520702931018381076954392791244917771863366291542254848586855920509486586508601) := rfl
  have hBridge2 : q11EdgeS001G037082P07LogP4 = N3.frac (2494103827010147231444036625458506203496404580894845273992095923788800055581402214698717921) (255666508211487387377622969013532186180558226266565776573363374550463535653855911898252453256762081) := rfl
  have hBridge3 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hInt4 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199349116891 : Int) * (-199349116891 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1999674138661 * 1999674138661 := rfl
  have hBridge8 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P07LogY ^ 2) = (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) := pow_two q11EdgeS001G037082P07LogY
  have hBridge10 : (q11EdgeS001G037082P07LogY ^ 2) = N3.frac (39740070405221581505881) (3998696660829612254872921) := hBridge9.trans hBridge8
  have hInt11 : (255666508211487387377622969013532186180558226266565776573363374550463535653855911898252453256762081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1022332812671241257911845349083095369845246949520702931018381076954392791244917771863366291542254848586855920509486586508601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2494103827010147231444036625458506203496404580894845273992095923788800055581402214698717921 : Int) * (39740070405221581505881 : Int) * (1022332812671241257911845349083095369845246949520702931018381076954392791244917771863366291542254848586855920509486586508601 : Int) = (99115861683315838908814318858530544602722788595777182644431313923202093218557361348067719645485718394655221593401 : Int) * 255666508211487387377622969013532186180558226266565776573363374550463535653855911898252453256762081 * 3998696660829612254872921 := rfl
  have hBridge15 : (q11EdgeS001G037082P07LogP4 * (q11EdgeS001G037082P07LogY ^ 2)) = N3.frac (99115861683315838908814318858530544602722788595777182644431313923202093218557361348067719645485718394655221593401) (1022332812671241257911845349083095369845246949520702931018381076954392791244917771863366291542254848586855920509486586508601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1022332812671241257911845349083095369845246949520702931018381076954392791244917771863366291542254848586855920509486586508601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1022332812671241257911845349083095369845246949520702931018381076954392791244917771863366291542254848586855920509486586508601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (99115861683315838908814318858530544602722788595777182644431313923202093218557361348067719645485718394655221593401 : Int) * 1022332812671241257911845349083095369845246949520702931018381076954392791244917771863366291542254848586855920509486586508601 = (99115861683315838908814318858530544602722788595777182644431313923202093218557361348067719645485718394655221593401 : Int) * 1022332812671241257911845349083095369845246949520702931018381076954392791244917771863366291542254848586855920509486586508601 := rfl
  have hBridge19 : (q11EdgeS001G037082P07LogP4 * (q11EdgeS001G037082P07LogY ^ 2)) = q11EdgeS001G037082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P07LogY ^ 2) 4 q11EdgeS001G037082P07LogP4 q11EdgeS001G037082P07LogP5 q11EdgeS001G037082P07LogP4_exact hBridge19
theorem q11EdgeS001G037082P07LogP6_exact : (q11EdgeS001G037082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P07LogP6 := by
  have hBridge1 : q11EdgeS001G037082P07LogP6 = N3.frac (3938871321569175493976401437628876965972084868570022676372092418022600615866817154304096167601286798934214534768198829259870541872291281) (4087998804285037926017058573938941461311563230964867057434588201713860590609707423146837974833130667399799237000436411457150732375888006578328493521) := rfl
  have hBridge2 : q11EdgeS001G037082P07LogP5 = N3.frac (99115861683315838908814318858530544602722788595777182644431313923202093218557361348067719645485718394655221593401) (1022332812671241257911845349083095369845246949520702931018381076954392791244917771863366291542254848586855920509486586508601) := rfl
  have hBridge3 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hInt4 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199349116891 : Int) * (-199349116891 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1999674138661 * 1999674138661 := rfl
  have hBridge8 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P07LogY ^ 2) = (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) := pow_two q11EdgeS001G037082P07LogY
  have hBridge10 : (q11EdgeS001G037082P07LogY ^ 2) = N3.frac (39740070405221581505881) (3998696660829612254872921) := hBridge9.trans hBridge8
  have hInt11 : (1022332812671241257911845349083095369845246949520702931018381076954392791244917771863366291542254848586855920509486586508601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4087998804285037926017058573938941461311563230964867057434588201713860590609707423146837974833130667399799237000436411457150732375888006578328493521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (99115861683315838908814318858530544602722788595777182644431313923202093218557361348067719645485718394655221593401 : Int) * (39740070405221581505881 : Int) * (4087998804285037926017058573938941461311563230964867057434588201713860590609707423146837974833130667399799237000436411457150732375888006578328493521 : Int) = (3938871321569175493976401437628876965972084868570022676372092418022600615866817154304096167601286798934214534768198829259870541872291281 : Int) * 1022332812671241257911845349083095369845246949520702931018381076954392791244917771863366291542254848586855920509486586508601 * 3998696660829612254872921 := rfl
  have hBridge15 : (q11EdgeS001G037082P07LogP5 * (q11EdgeS001G037082P07LogY ^ 2)) = N3.frac (3938871321569175493976401437628876965972084868570022676372092418022600615866817154304096167601286798934214534768198829259870541872291281) (4087998804285037926017058573938941461311563230964867057434588201713860590609707423146837974833130667399799237000436411457150732375888006578328493521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4087998804285037926017058573938941461311563230964867057434588201713860590609707423146837974833130667399799237000436411457150732375888006578328493521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4087998804285037926017058573938941461311563230964867057434588201713860590609707423146837974833130667399799237000436411457150732375888006578328493521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3938871321569175493976401437628876965972084868570022676372092418022600615866817154304096167601286798934214534768198829259870541872291281 : Int) * 4087998804285037926017058573938941461311563230964867057434588201713860590609707423146837974833130667399799237000436411457150732375888006578328493521 = (3938871321569175493976401437628876965972084868570022676372092418022600615866817154304096167601286798934214534768198829259870541872291281 : Int) * 4087998804285037926017058573938941461311563230964867057434588201713860590609707423146837974833130667399799237000436411457150732375888006578328493521 := rfl
  have hBridge19 : (q11EdgeS001G037082P07LogP5 * (q11EdgeS001G037082P07LogY ^ 2)) = q11EdgeS001G037082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P07LogY ^ 2) 5 q11EdgeS001G037082P07LogP5 q11EdgeS001G037082P07LogP6 q11EdgeS001G037082P07LogP5_exact hBridge19
def q11EdgeS001G037082P07LogPositive : QI := ⟨((271085201937 : Rat) / 549755813888), ((542170403877 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082P07LogPositive_exact : logPos q11EdgeS001G037082P07LogArgument q11EdgeS001G037082P07LogK = q11EdgeS001G037082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082P07LogArgument q11EdgeS001G037082P07LogK q11EdgeS001G037082P07LogDown q11EdgeS001G037082P07LogUp q11EdgeS001G037082P07LogY q11EdgeS001G037082P07LogH0 q11EdgeS001G037082P07LogP6 q11EdgeS001G037082P07LogPositive
    q11EdgeS001G037082P07LogDown_exact q11EdgeS001G037082P07LogUp_exact q11EdgeS001G037082P07LogY_exact q11EdgeS001G037082P07LogH0_exact q11EdgeS001G037082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P07LogDown = N3.frac (900162510885) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082P07LogUp = N3.frac (450081255443) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G037082P07LogY = N3.frac (-199349116891) (1999674138661) := rfl
  have hBridge7 : q11EdgeS001G037082P07LogH0 = N3.frac (3554188708811559013635457211446824925670364257313348620852097870334375520005881069484704686144713862096048530493581397412480268) (3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465) := rfl
  have hBridge8 : q11EdgeS001G037082P07LogP6 = N3.frac (3938871321569175493976401437628876965972084868570022676372092418022600615866817154304096167601286798934214534768198829259870541872291281) (4087998804285037926017058573938941461311563230964867057434588201713860590609707423146837974833130667399799237000436411457150732375888006578328493521) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (900162510885 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900162510884 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1999674138661 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1999674138660 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-199349116891 : Int) * 1 < (0 : Int) * 1999674138661 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199349116890 rfl
  have hBridge16 : q11EdgeS001G037082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G037082P07LogY) = N3.frac (199349116891) (1999674138661) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-199349116891) (1999674138661))
  have hInt18 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7083612066080232937417763407142334383345154593334105102987037103874419073374866647249206324918261448140673777612023503950261995922922099365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-199349116891 : Int) * (3554188708811559013635457211446824925670364257313348620852097870334375520005881069484704686144713862096048530493581397412480268 : Int) * (7083612066080232937417763407142334383345154593334105102987037103874419073374866647249206324918261448140673777612023503950261995922922099365 : Int) = (-708524380365547839501159422506942005338273830865707135832878498375859586793141294328150487614878031836733232774573735918003653887763006788 : Int) * 1999674138661 * 3542383195905850958664544134572925456513780680089235655978690431646971021663640079506564200193913050353455764565371022252302465 := rfl
  have hBridge22 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogH0) = N3.frac (-708524380365547839501159422506942005338273830865707135832878498375859586793141294328150487614878031836733232774573735918003653887763006788) (7083612066080232937417763407142334383345154593334105102987037103874419073374866647249206324918261448140673777612023503950261995922922099365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (7083612066080232937417763407142334383345154593334105102987037103874419073374866647249206324918261448140673777612023503950261995922922099365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7083612066080232937417763407142334383345154593334105102987037103874419073374866647249206324918261448140673777612023503950261995922922099365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-708524380365547839501159422506942005338273830865707135832878498375859586793141294328150487614878031836733232774573735918003653887763006788 : Int) * (7083612066080232937417763407142334383345154593334105102987037103874419073374866647249206324918261448140673777612023503950261995922922099365 : Int) = (-1417048760731095679002318845013884010676547661731414271665756996751719173586282588656300975229756063673466465549147471836007307775526013576 : Int) * 1 * 7083612066080232937417763407142334383345154593334105102987037103874419073374866647249206324918261448140673777612023503950261995922922099365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogH0)) = N3.frac (-1417048760731095679002318845013884010676547661731414271665756996751719173586282588656300975229756063673466465549147471836007307775526013576) (7083612066080232937417763407142334383345154593334105102987037103874419073374866647249206324918261448140673777612023503950261995922922099365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4087998804285037926017058573938941461311563230964867057434588201713860590609707423146837974833130667399799237000436411457150732375888006578328493521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8174665487805881130637879446234137748654300859239108737027883778611397100512499436206371081450166162538757611773172682361679682672999175639519332110719394115381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199349116891 : Int) * (3938871321569175493976401437628876965972084868570022676372092418022600615866817154304096167601286798934214534768198829259870541872291281 : Int) * (8174665487805881130637879446234137748654300859239108737027883778611397100512499436206371081450166162538757611773172682361679682672999175639519332110719394115381 : Int) = (785210519502101215091194316585419440166626575907537822530620915250642245252242722181491250675254049162751947510776852003655283667226904570069127371 : Int) * 1999674138661 * 4087998804285037926017058573938941461311563230964867057434588201713860590609707423146837974833130667399799237000436411457150732375888006578328493521 := rfl
  have hBridge32 : ((-q11EdgeS001G037082P07LogY) * q11EdgeS001G037082P07LogP6) = N3.frac (785210519502101215091194316585419440166626575907537822530620915250642245252242722181491250675254049162751947510776852003655283667226904570069127371) (8174665487805881130637879446234137748654300859239108737027883778611397100512499436206371081450166162538757611773172682361679682672999175639519332110719394115381) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1999674138661 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-199349116891 : Int) * (-199349116891 : Int) * (3998696660829612254872921 : Int) = (39740070405221581505881 : Int) * 1999674138661 * 1999674138661 := rfl
  have hBridge37 : (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) = N3.frac (39740070405221581505881) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G037082P07LogY ^ 2) = (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogY) := pow_two q11EdgeS001G037082P07LogY
  have hBridge39 : (q11EdgeS001G037082P07LogY ^ 2) = N3.frac (39740070405221581505881) (3998696660829612254872921) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3998696660829612254872921 - (39740070405221581505881 : Int) * 1) * (3998696660829612254872921 : Int) = (3958956590424390673367040 : Int) * 1 * 3998696660829612254872921 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G037082P07LogY ^ 2)) = N3.frac (3958956590424390673367040) (3998696660829612254872921) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8174665487805881130637879446234137748654300859239108737027883778611397100512499436206371081450166162538757611773172682361679682672999175639519332110719394115381 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3998696660829612254872921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8093423570856586594782046616106371707587189090489246184831245872266926074097754565696425271777110446353168841091396461552251847634514439019814688083588614717440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3958956590424390673367040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (785210519502101215091194316585419440166626575907537822530620915250642245252242722181491250675254049162751947510776852003655283667226904570069127371 : Int) * 3998696660829612254872921 * (8093423570856586594782046616106371707587189090489246184831245872266926074097754565696425271777110446353168841091396461552251847634514439019814688083588614717440 : Int) = (785210519502101215091194316585419440166626575907537822530620915250642245252242722181491250675254049162751947510776852003655283667226904570069127371 : Int) * 8174665487805881130637879446234137748654300859239108737027883778611397100512499436206371081450166162538757611773172682361679682672999175639519332110719394115381 * (3958956590424390673367040 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G037082P07LogY) * q11EdgeS001G037082P07LogP6) / ((1 : Rat) - (q11EdgeS001G037082P07LogY ^ 2))) = N3.frac (785210519502101215091194316585419440166626575907537822530620915250642245252242722181491250675254049162751947510776852003655283667226904570069127371) (8093423570856586594782046616106371707587189090489246184831245872266926074097754565696425271777110446353168841091396461552251847634514439019814688083588614717440) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8093423570856586594782046616106371707587189090489246184831245872266926074097754565696425271777110446353168841091396461552251847634514439019814688083588614717440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4046711785428293297391023308053185853793594545244623092415622936133463037048877282848212635888555223176584420545698230776125923817257219509907344041794307358720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (785210519502101215091194316585419440166626575907537822530620915250642245252242722181491250675254049162751947510776852003655283667226904570069127371 : Int) * (4046711785428293297391023308053185853793594545244623092415622936133463037048877282848212635888555223176584420545698230776125923817257219509907344041794307358720 : Int) = (785210519502101215091194316585419440166626575907537822530620915250642245252242722181491250675254049162751947510776852003655283667226904570069127371 : Int) * 1 * 8093423570856586594782046616106371707587189090489246184831245872266926074097754565696425271777110446353168841091396461552251847634514439019814688083588614717440 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G037082P07LogY) * q11EdgeS001G037082P07LogP6) / ((1 : Rat) - (q11EdgeS001G037082P07LogY ^ 2)))) = N3.frac (785210519502101215091194316585419440166626575907537822530620915250642245252242722181491250675254049162751947510776852003655283667226904570069127371) (4046711785428293297391023308053185853793594545244623092415622936133463037048877282848212635888555223176584420545698230776125923817257219509907344041794307358720) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G037082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G037082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G037082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G037082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((450081255443 : Int) * 1099511627776 - (900162510885 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G037082P07LogUp - q11EdgeS001G037082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900162510885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (900162510885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (900162510885 : Int) = (1 : Int) * 1099511627776 * (900162510885 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G037082P07LogUp - q11EdgeS001G037082P07LogDown) / q11EdgeS001G037082P07LogDown) = N3.frac (1) (900162510885) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (7083612066080232937417763407142334383345154593334105102987037103874419073374866647249206324918261448140673777612023503950261995922922099365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4046711785428293297391023308053185853793594545244623092415622936133463037048877282848212635888555223176584420545698230776125923817257219509907344041794307358720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28326982497998053081737163156372300976555161816712361646909360552934241259342140979937488451219886562236090943819887615432881466720800536569351408292560151511040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1417048760731095679002318845013884010676547661731414271665756996751719173586282588656300975229756063673466465549147471836007307775526013576 : Int) * 4046711785428293297391023308053185853793594545244623092415622936133463037048877282848212635888555223176584420545698230776125923817257219509907344041794307358720 - (785210519502101215091194316585419440166626575907537822530620915250642245252242722181491250675254049162751947510776852003655283667226904570069127371 : Int) * 7083612066080232937417763407142334383345154593334105102987037103874419073374866647249206324918261448140673777612023503950261995922922099365) * (28326982497998053081737163156372300976555161816712361646909360552934241259342140979937488451219886562236090943819887615432881466720800536569351408292560151511040 : Int) = (-5666701545711644689866165275300418326661133049585740704807807554035250662848055253329047807894066832978212523158632499667973086519548543759000291277904468407693 : Int) * 7083612066080232937417763407142334383345154593334105102987037103874419073374866647249206324918261448140673777612023503950261995922922099365 * 4046711785428293297391023308053185853793594545244623092415622936133463037048877282848212635888555223176584420545698230776125923817257219509907344041794307358720 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P07LogY) * q11EdgeS001G037082P07LogP6) / ((1 : Rat) - (q11EdgeS001G037082P07LogY ^ 2))))) = N3.frac (-5666701545711644689866165275300418326661133049585740704807807554035250662848055253329047807894066832978212523158632499667973086519548543759000291277904468407693) (28326982497998053081737163156372300976555161816712361646909360552934241259342140979937488451219886562236090943819887615432881466720800536569351408292560151511040) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G037082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28326982497998053081737163156372300976555161816712361646909360552934241259342140979937488451219886562236090943819887615432881466720800536569351408292560151511040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2701471566963010128186909022938947770743862325354801335040031485837387205061163042062519879457462936614617437726963769477165362045364431054053440884834304000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5666701545711644689866165275300418326661133049585740704807807554035250662848055253329047807894066832978212523158632499667973086519548543759000291277904468407693 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 28326982497998053081737163156372300976555161816712361646909360552934241259342140979937488451219886562236090943819887615432881466720800536569351408292560151511040) * (2701471566963010128186909022938947770743862325354801335040031485837387205061163042062519879457462936614617437726963769477165362045364431054053440884834304000000000000000000000 : Int) = (1332098627714788668529674747815689786988451376312021349727161275186712740714166293267585922358503118294888677689417781813433810820958071974315257702672702177804890495694512643 : Int) * 28326982497998053081737163156372300976555161816712361646909360552934241259342140979937488451219886562236090943819887615432881466720800536569351408292560151511040 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P07LogY) * q11EdgeS001G037082P07LogP6) / ((1 : Rat) - (q11EdgeS001G037082P07LogY ^ 2))))) + ((q11EdgeS001G037082P07LogK : Rat) * L2.lo)) = N3.frac (1332098627714788668529674747815689786988451376312021349727161275186712740714166293267585922358503118294888677689417781813433810820958071974315257702672702177804890495694512643) (2701471566963010128186909022938947770743862325354801335040031485837387205061163042062519879457462936614617437726963769477165362045364431054053440884834304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (7083612066080232937417763407142334383345154593334105102987037103874419073374866647249206324918261448140673777612023503950261995922922099365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4046711785428293297391023308053185853793594545244623092415622936133463037048877282848212635888555223176584420545698230776125923817257219509907344041794307358720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (28326982497998053081737163156372300976555161816712361646909360552934241259342140979937488451219886562236090943819887615432881466720800536569351408292560151511040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1417048760731095679002318845013884010676547661731414271665756996751719173586282588656300975229756063673466465549147471836007307775526013576 : Int) * 4046711785428293297391023308053185853793594545244623092415622936133463037048877282848212635888555223176584420545698230776125923817257219509907344041794307358720 + (785210519502101215091194316585419440166626575907537822530620915250642245252242722181491250675254049162751947510776852003655283667226904570069127371 : Int) * 7083612066080232937417763407142334383345154593334105102987037103874419073374866647249206324918261448140673777612023503950261995922922099365) * (28326982497998053081737163156372300976555161816712361646909360552934241259342140979937488451219886562236090943819887615432881466720800536569351408292560151511040 : Int) = (-5666701545700651742593135858289141606228937177423407932745102024519821970034546261895516409783525955468758966470353972402822210591497369787659114613923500624499 : Int) * 7083612066080232937417763407142334383345154593334105102987037103874419073374866647249206324918261448140673777612023503950261995922922099365 * 4046711785428293297391023308053185853793594545244623092415622936133463037048877282848212635888555223176584420545698230776125923817257219509907344041794307358720 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P07LogY) * q11EdgeS001G037082P07LogP6) / ((1 : Rat) - (q11EdgeS001G037082P07LogY ^ 2))))) = N3.frac (-5666701545700651742593135858289141606228937177423407932745102024519821970034546261895516409783525955468758966470353972402822210591497369787659114613923500624499) (28326982497998053081737163156372300976555161816712361646909360552934241259342140979937488451219886562236090943819887615432881466720800536569351408292560151511040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (28326982497998053081737163156372300976555161816712361646909360552934241259342140979937488451219886562236090943819887615432881466720800536569351408292560151511040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900162510885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (1888465499866536872115810877091486731770344121114157443127290703528949417289476065329165896747992437482406062921325841028858764448053369104623427219504010100736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5666701545700651742593135858289141606228937177423407932745102024519821970034546261895516409783525955468758966470353972402822210591497369787659114613923500624499 : Int) * 900162510885 + (1 : Int) * 28326982497998053081737163156372300976555161816712361646909360552934241259342140979937488451219886562236090943819887615432881466720800536569351408292560151511040) * (1888465499866536872115810877091486731770344121114157443127290703528949417289476065329165896747992437482406062921325841028858764448053369104623427219504010100736 : Int) = (-377780103044612199988819268291912482844373773874731619998236661507839566948859778722555563693537715162150273887251046178004822123199481559371514643513215363933 : Int) * 28326982497998053081737163156372300976555161816712361646909360552934241259342140979937488451219886562236090943819887615432881466720800536569351408292560151511040 * 900162510885 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P07LogY) * q11EdgeS001G037082P07LogP6) / ((1 : Rat) - (q11EdgeS001G037082P07LogY ^ 2))))) + ((q11EdgeS001G037082P07LogUp - q11EdgeS001G037082P07LogDown) / q11EdgeS001G037082P07LogDown)) = N3.frac (-377780103044612199988819268291912482844373773874731619998236661507839566948859778722555563693537715162150273887251046178004822123199481559371514643513215363933) (1888465499866536872115810877091486731770344121114157443127290703528949417289476065329165896747992437482406062921325841028858764448053369104623427219504010100736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G037082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (1888465499866536872115810877091486731770344121114157443127290703528949417289476065329165896747992437482406062921325841028858764448053369104623427219504010100736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (900490522321003376062303007646315923581287441784933778346677161945795735020387680687506626485820978871539145908987923159055120681788143684684480294944768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-377780103044612199988819268291912482844373773874731619998236661507839566948859778722555563693537715162150273887251046178004822123199481559371514643513215363933 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1888465499866536872115810877091486731770344121114157443127290703528949417289476065329165896747992437482406062921325841028858764448053369104623427219504010100736) * (900490522321003376062303007646315923581287441784933778346677161945795735020387680687506626485820978871539145908987923159055120681788143684684480294944768000000000000000000000 : Int) = (444032875906279376951342440194307215305623611078220357701806748903153562810676710902441989739107796485192229088772967446268989619234260583536033938735464479866242725767334399 : Int) * 1888465499866536872115810877091486731770344121114157443127290703528949417289476065329165896747992437482406062921325841028858764448053369104623427219504010100736 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P07LogY) * q11EdgeS001G037082P07LogP6) / ((1 : Rat) - (q11EdgeS001G037082P07LogY ^ 2))))) + ((q11EdgeS001G037082P07LogUp - q11EdgeS001G037082P07LogDown) / q11EdgeS001G037082P07LogDown)) + ((q11EdgeS001G037082P07LogK : Rat) * L2.hi)) = N3.frac (444032875906279376951342440194307215305623611078220357701806748903153562810676710902441989739107796485192229088772967446268989619234260583536033938735464479866242725767334399) (900490522321003376062303007646315923581287441784933778346677161945795735020387680687506626485820978871539145908987923159055120681788143684684480294944768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2701471566963010128186909022938947770743862325354801335040031485837387205061163042062519879457462936614617437726963769477165362045364431054053440884834304000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (542170403874 : Int) * 2701471566963010128186909022938947770743862325354801335040031485837387205061163042062519879457462936614617437726963769477165362045364431054053440884834304000000000000000000000 ≤ (1332098627714788668529674747815689786988451376312021349727161275186712740714166293267585922358503118294888677689417781813433810820958071974315257702672702177804890495694512643 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2400279185053410204167334815139079337992691751687408526081871812220386466196734426733640283451737082572968414207640318967788318235553490348586476029021631454505115735941971968 rfl
  have hInt115 : (1332098627714788668529674747815689786988451376312021349727161275186712740714166293267585922358503118294888677689417781813433810820958071974315257702672702177804890495694512643 : Int) * 1099511627776 < ((542170403874 : Int)+1) * 2701471566963010128186909022938947770743862325354801335040031485837387205061163042062519879457462936614617437726963769477165362045364431054053440884834304000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 301192381909599924019574207799868432751170573667392808958159673617000738864428615328879596005725854041649023519323450509377043809810940705466964855812672545494884264058028031 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P07LogY) * q11EdgeS001G037082P07LogP6) / ((1 : Rat) - (q11EdgeS001G037082P07LogY ^ 2))))) + ((q11EdgeS001G037082P07LogK : Rat) * L2.lo))) = N3.frac (542170403874) 1099511627776 := root129_rdn_cert (542170403874 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (900490522321003376062303007646315923581287441784933778346677161945795735020387680687506626485820978871539145908987923159055120681788143684684480294944768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((542170403877 : Int)-1) * 900490522321003376062303007646315923581287441784933778346677161945795735020387680687506626485820978871539145908987923159055120681788143684684480294944768000000000000000000000 < (444032875906279376951342440194307215305623611078220357701806748903153562810676710902441989739107796485192229088772967446268989619234260583536033938735464479866242725767334399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 483255654331290572142035577751353314808827019801896467951344749459142183997365042214864177150197826442587205801706027604109953477756824790842741644040950161561023693008666623 rfl
  have hInt119 : (444032875906279376951342440194307215305623611078220357701806748903153562810676710902441989739107796485192229088772967446268989619234260583536033938735464479866242725767334399 : Int) * 1099511627776 ≤ (542170403877 : Int) * 900490522321003376062303007646315923581287441784933778346677161945795735020387680687506626485820978871539145908987923159055120681788143684684480294944768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 417234867989712803920267429894962608772460421983037310395332412486653551023022638472642449335623152428951940107281895554945167204031318893841738650903817838438976306991333376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P07LogY) * q11EdgeS001G037082P07LogP6) / ((1 : Rat) - (q11EdgeS001G037082P07LogY ^ 2))))) + ((q11EdgeS001G037082P07LogUp - q11EdgeS001G037082P07LogDown) / q11EdgeS001G037082P07LogDown)) + ((q11EdgeS001G037082P07LogK : Rat) * L2.hi))) = N3.frac (542170403877) 1099511627776 := root129_rup_cert (542170403877 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G037082P07LogPositive.lo = N3.frac (271085201937) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G037082P07LogPositive.hi = N3.frac (542170403877) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (542170403874 : Int) * 549755813888 = (271085201937 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G037082P07LogY) * q11EdgeS001G037082P07LogP6) / ((1 : Rat) - (q11EdgeS001G037082P07LogY ^ 2))))) + ((q11EdgeS001G037082P07LogK : Rat) * L2.lo))) = q11EdgeS001G037082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (542170403877 : Int) * 1099511627776 = (542170403877 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G037082P07LogY * q11EdgeS001G037082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G037082P07LogY) * q11EdgeS001G037082P07LogP6) / ((1 : Rat) - (q11EdgeS001G037082P07LogY ^ 2))))) + ((q11EdgeS001G037082P07LogUp - q11EdgeS001G037082P07LogDown) / q11EdgeS001G037082P07LogDown)) + ((q11EdgeS001G037082P07LogK : Rat) * L2.hi))) = q11EdgeS001G037082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G037082P07LogValue : QI := ⟨((271085201937 : Rat) / 549755813888), ((542170403877 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082P07LogValue_exact : logI q11EdgeS001G037082P07LogArgument = q11EdgeS001G037082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082P07LogArgument q11EdgeS001G037082P07LogK q11EdgeS001G037082P07LogPositive q11EdgeS001G037082P07LogValue q11EdgeS001G037082P07LogK_exact q11EdgeS001G037082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P07LogArgument = N3.frac (157261347103658514512209256766532638889) (96044146278660289200353133927937890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (96044146278660289200353133927937890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96044146278660289200353133927937890624 rfl
  have hInt7 : (0 : Int) * 96044146278660289200353133927937890625 < (157261347103658514512209256766532638889 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 157261347103658514512209256766532638888 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P07LogPositive.lo = N3.frac (271085201937) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G037082P07LogPositive.hi = N3.frac (542170403877) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G037082P07LogValue.lo = N3.frac (271085201937) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G037082P07LogValue.hi = N3.frac (542170403877) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (271085201937 : Int) * 549755813888 = (271085201937 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G037082P07LogPositive.lo = q11EdgeS001G037082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (542170403877 : Int) * 1099511627776 = (542170403877 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G037082P07LogPositive.hi = q11EdgeS001G037082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082P07AtanMagnitude : Rat := ((12469567115944791667 : Rat) / 1330880552343750000)
def q11EdgeS001G037082P07AtanReduced : Rat := ((1330880552343750000 : Rat) / 12469567115944791667)
def q11EdgeS001G037082P07AtanRatio : Rat := ((1330880552343750000 : Rat) / 12469567115944791667)
def q11EdgeS001G037082P07AtanDown : Rat := ((117351198231 : Rat) / 1099511627776)
def q11EdgeS001G037082P07AtanUp : Rat := ((14668899779 : Rat) / 137438953472)
def q11EdgeS001G037082P07AtanIndex : Nat := 0
theorem q11EdgeS001G037082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082P07AtanArgument = q11EdgeS001G037082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082P07AtanArgument = N3.frac (12469567115944791667) (1330880552343750000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1330880552343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1330880552343749999 rfl
  have hInt5 : (0 : Int) * 1330880552343750000 ≤ (12469567115944791667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12469567115944791667 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082P07AtanMagnitude = N3.frac (12469567115944791667) (1330880552343750000) := rfl
  have hInt8 : (1330880552343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1330880552343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12469567115944791667 : Int) * 1330880552343750000 = (12469567115944791667 : Int) * 1330880552343750000 := rfl
  have hBridge11 : q11EdgeS001G037082P07AtanArgument = q11EdgeS001G037082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082P07AtanMagnitude = q11EdgeS001G037082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G037082P07AtanMagnitude = N3.frac (12469567115944791667) (1330880552343750000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1330880552343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1330880552343749999 rfl
  have hInt5 : (1 : Int) * 1330880552343750000 < (12469567115944791667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11138686563601041666 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1330880552343750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12469567115944791667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12469567115944791667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1330880552343750000 * (12469567115944791667 : Int) = (1330880552343750000 : Int) * 1 * (12469567115944791667 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082P07AtanMagnitude) = N3.frac (1330880552343750000) (12469567115944791667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082P07AtanReduced = N3.frac (1330880552343750000) (12469567115944791667) := rfl
  have hInt14 : (12469567115944791667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12469567115944791667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1330880552343750000 : Int) * 12469567115944791667 = (1330880552343750000 : Int) * 12469567115944791667 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082P07AtanMagnitude) = q11EdgeS001G037082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082P07AtanIndex_exact : atIdx q11EdgeS001G037082P07AtanReduced = q11EdgeS001G037082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G037082P07AtanReduced = N3.frac (1330880552343750000) (12469567115944791667) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12469567115944791667 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12469567115944791666 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1330880552343750000 : Int) * 8 < (1 : Int) * 12469567115944791667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1822522697194791666 rfl
  have hBridge13 : q11EdgeS001G037082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082P07AtanIndex]
theorem q11EdgeS001G037082P07AtanRatio_exact : (q11EdgeS001G037082P07AtanReduced - (q11EdgeS001G037082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082P07AtanReduced * ((q11EdgeS001G037082P07AtanIndex : Rat) / 4)) = q11EdgeS001G037082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G037082P07AtanReduced = N3.frac (1330880552343750000) (12469567115944791667) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12469567115944791667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12469567115944791667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1330880552343750000 : Int) * 1 - (0 : Int) * 12469567115944791667) * (12469567115944791667 : Int) = (1330880552343750000 : Int) * 12469567115944791667 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082P07AtanReduced - ((q11EdgeS001G037082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1330880552343750000) (12469567115944791667) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12469567115944791667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1330880552343750000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12469567115944791667 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082P07AtanReduced * ((q11EdgeS001G037082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082P07AtanReduced * ((q11EdgeS001G037082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12469567115944791667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12469567115944791667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1330880552343750000 : Int) * 1 * (12469567115944791667 : Int) = (1330880552343750000 : Int) * 12469567115944791667 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P07AtanReduced - ((q11EdgeS001G037082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P07AtanReduced * ((q11EdgeS001G037082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1330880552343750000) (12469567115944791667) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082P07AtanRatio = N3.frac (1330880552343750000) (12469567115944791667) := rfl
  have hInt35 : (12469567115944791667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12469567115944791667 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1330880552343750000 : Int) * 12469567115944791667 = (1330880552343750000 : Int) * 12469567115944791667 := rfl
  have hBridge38 : ((q11EdgeS001G037082P07AtanReduced - ((q11EdgeS001G037082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P07AtanReduced * ((q11EdgeS001G037082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082P07AtanDown_exact : rdn q11EdgeS001G037082P07AtanRatio = q11EdgeS001G037082P07AtanDown := by
  have hBridge1 : q11EdgeS001G037082P07AtanRatio = N3.frac (1330880552343750000) (12469567115944791667) := rfl
  have hInt2 : 0 < (12469567115944791667 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (117351198231 : Int) * 12469567115944791667 ≤ (1330880552343750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4902326633886058923 rfl
  have hInt4 : (1330880552343750000 : Int) * 1099511627776 < ((117351198231 : Int)+1) * 12469567115944791667 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7567240482058732743 rfl
  have hBridge5 : (rdn q11EdgeS001G037082P07AtanRatio) = N3.frac (117351198231) 1099511627776 := root129_rdn_cert (117351198231 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117351198231 : Int) * 1099511627776 = (117351198231 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082P07AtanRatio) = q11EdgeS001G037082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082P07AtanUp_exact : rup q11EdgeS001G037082P07AtanRatio = q11EdgeS001G037082P07AtanUp := by
  have hBridge1 : q11EdgeS001G037082P07AtanRatio = N3.frac (1330880552343750000) (12469567115944791667) := rfl
  have hInt2 : 0 < (12469567115944791667 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((117351198232 : Int)-1) * 12469567115944791667 < (1330880552343750000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4902326633886058922 rfl
  have hInt4 : (1330880552343750000 : Int) * 1099511627776 ≤ (117351198232 : Int) * 12469567115944791667 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7567240482058732744 rfl
  have hBridge5 : (rup q11EdgeS001G037082P07AtanRatio) = N3.frac (117351198232) 1099511627776 := root129_rup_cert (117351198232 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P07AtanUp = N3.frac (14668899779) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (117351198232 : Int) * 137438953472 = (14668899779 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082P07AtanRatio) = q11EdgeS001G037082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082P07AtanH0 : Rat := ((990416829297860195125297310816136097569075780300443858049902621310061752879222969194729150304209615407673092817315490258157 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G037082P07AtanH1 : Rat := ((816779697869648908202156172935853296712288712213532671458759575921640738709223086985138790503884969 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G037082P07AtanH2 : Rat := ((134949967234488567207878764754088890172820173957395282830131676240102156877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G037082P07AtanH3 : Rat := ((15935408516993023261128766858848790618620804275175 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G037082P07AtanH4 : Rat := ((13174242282224657804003687 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G037082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P07AtanP1 : Rat := ((13771303726251457529361 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G037082P07AtanP2 : Rat := ((189648806320667279098103018287244338177068321 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G037082P07AtanP3 : Rat := ((2611711313162946271733645809985897313930632479842805216544760472881 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G037082P07AtanP4 : Rat := ((35966669738853969311275492450524804412422414176009486424012469179367545324186186301759041 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G037082P07AtanP5 : Rat := ((495307932995535204458133105186978559751451607873390151768147740734565085610540027438911487882891956058204702801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G037082P07AtanP6 : Rat := ((6821035983303321211622421256822327909980079923999086868845592132955245397038286580464101858026659677217975196324230667405530736440161 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G037082P07AtanH6_exact : hsum (-q11EdgeS001G037082P07AtanDown ^ 2) 6 0 = q11EdgeS001G037082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117351198231 : Int) * (117351198231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13771303726251457529361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07AtanDown ^ 2) = (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) := pow_two q11EdgeS001G037082P07AtanDown
  have hBridge8 : (q11EdgeS001G037082P07AtanDown ^ 2) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P07AtanDown ^ 2)) = N3.frac (-13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082P07AtanH5_exact : hsum (-q11EdgeS001G037082P07AtanDown ^ 2) 5 1 = q11EdgeS001G037082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117351198231 : Int) * (117351198231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13771303726251457529361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07AtanDown ^ 2) = (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) := pow_two q11EdgeS001G037082P07AtanDown
  have hBridge8 : (q11EdgeS001G037082P07AtanDown ^ 2) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P07AtanDown ^ 2)) = N3.frac (-13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13771303726251457529361 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH6)) = q11EdgeS001G037082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P07AtanDown ^ 2) 5 0 q11EdgeS001G037082P07AtanH6 q11EdgeS001G037082P07AtanH5 q11EdgeS001G037082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e0a8e1647d6d2b4b : q11EdgeS001G037082P07AtanH4 = N3.frac (13174242282224657804003687) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P07AtanH4_exact : hsum (-q11EdgeS001G037082P07AtanDown ^ 2) 4 2 = q11EdgeS001G037082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117351198231 : Int) * (117351198231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13771303726251457529361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07AtanDown ^ 2) = (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) := pow_two q11EdgeS001G037082P07AtanDown
  have hBridge8 : (q11EdgeS001G037082P07AtanDown ^ 2) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P07AtanDown ^ 2)) = N3.frac (-13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P07AtanH4 = N3.frac (13174242282224657804003687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e0a8e1647d6d2b4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13771303726251457529361 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13771303726251457529361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH5) = N3.frac (-13771303726251457529361) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13771303726251457529361 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13174242282224657804003687 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH5)) = N3.frac (13174242282224657804003687) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13174242282224657804003687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13174242282224657804003687 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH5)) = q11EdgeS001G037082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P07AtanDown ^ 2) 4 1 q11EdgeS001G037082P07AtanH5 q11EdgeS001G037082P07AtanH4 q11EdgeS001G037082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2aa486c1564e25a9 : q11EdgeS001G037082P07AtanH3 = N3.frac (15935408516993023261128766858848790618620804275175) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P07AtanH3_exact : hsum (-q11EdgeS001G037082P07AtanDown ^ 2) 3 3 = q11EdgeS001G037082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117351198231 : Int) * (117351198231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13771303726251457529361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07AtanDown ^ 2) = (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) := pow_two q11EdgeS001G037082P07AtanDown
  have hBridge8 : (q11EdgeS001G037082P07AtanDown ^ 2) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P07AtanDown ^ 2)) = N3.frac (-13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P07AtanH3 = N3.frac (15935408516993023261128766858848790618620804275175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2aa486c1564e25a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P07AtanH4 = N3.frac (13174242282224657804003687) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e0a8e1647d6d2b4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13771303726251457529361 : Int) * (13174242282224657804003687 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-20158499092415548444538043004331799656350528223 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH4) = N3.frac (-20158499092415548444538043004331799656350528223) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-20158499092415548444538043004331799656350528223 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15935408516993023261128766858848790618620804275175 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH4)) = N3.frac (15935408516993023261128766858848790618620804275175) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15935408516993023261128766858848790618620804275175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15935408516993023261128766858848790618620804275175 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH4)) = q11EdgeS001G037082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P07AtanDown ^ 2) 3 2 q11EdgeS001G037082P07AtanH4 q11EdgeS001G037082P07AtanH3 q11EdgeS001G037082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1ea5130e6b79ac31 : q11EdgeS001G037082P07AtanH2 = N3.frac (134949967234488567207878764754088890172820173957395282830131676240102156877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P07AtanH2_exact : hsum (-q11EdgeS001G037082P07AtanDown ^ 2) 2 4 = q11EdgeS001G037082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117351198231 : Int) * (117351198231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13771303726251457529361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07AtanDown ^ 2) = (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) := pow_two q11EdgeS001G037082P07AtanDown
  have hBridge8 : (q11EdgeS001G037082P07AtanDown ^ 2) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P07AtanDown ^ 2)) = N3.frac (-13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P07AtanH2 = N3.frac (134949967234488567207878764754088890172820173957395282830131676240102156877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ea5130e6b79ac31
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P07AtanH3 = N3.frac (15935408516993023261128766858848790618620804275175) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2aa486c1564e25a9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13771303726251457529361 : Int) * (15935408516993023261128766858848790618620804275175 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-219451350689405234007028560623167109179217220405475389046400251885913175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH3) = N3.frac (-219451350689405234007028560623167109179217220405475389046400251885913175) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-219451350689405234007028560623167109179217220405475389046400251885913175 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134949967234488567207878764754088890172820173957395282830131676240102156877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH3)) = N3.frac (134949967234488567207878764754088890172820173957395282830131676240102156877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134949967234488567207878764754088890172820173957395282830131676240102156877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134949967234488567207878764754088890172820173957395282830131676240102156877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH3)) = q11EdgeS001G037082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P07AtanDown ^ 2) 2 3 q11EdgeS001G037082P07AtanH3 q11EdgeS001G037082P07AtanH2 q11EdgeS001G037082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_431f13eefcda8666 : q11EdgeS001G037082P07AtanH1 = N3.frac (816779697869648908202156172935853296712288712213532671458759575921640738709223086985138790503884969) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P07AtanH1_exact : hsum (-q11EdgeS001G037082P07AtanDown ^ 2) 1 5 = q11EdgeS001G037082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117351198231 : Int) * (117351198231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13771303726251457529361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07AtanDown ^ 2) = (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) := pow_two q11EdgeS001G037082P07AtanDown
  have hBridge8 : (q11EdgeS001G037082P07AtanDown ^ 2) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P07AtanDown ^ 2)) = N3.frac (-13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P07AtanH1 = N3.frac (816779697869648908202156172935853296712288712213532671458759575921640738709223086985138790503884969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_431f13eefcda8666
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P07AtanH2 = N3.frac (134949967234488567207878764754088890172820173957395282830131676240102156877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_1ea5130e6b79ac31
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13771303726251457529361 : Int) * (134949967234488567207878764754088890172820173957395282830131676240102156877 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1858436986633824506642394646474755803250842964592881656950481029971285238774508257900537655565597 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH2) = N3.frac (-1858436986633824506642394646474755803250842964592881656950481029971285238774508257900537655565597) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1858436986633824506642394646474755803250842964592881656950481029971285238774508257900537655565597 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816779697869648908202156172935853296712288712213532671458759575921640738709223086985138790503884969 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH2)) = N3.frac (816779697869648908202156172935853296712288712213532671458759575921640738709223086985138790503884969) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816779697869648908202156172935853296712288712213532671458759575921640738709223086985138790503884969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816779697869648908202156172935853296712288712213532671458759575921640738709223086985138790503884969 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH2)) = q11EdgeS001G037082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P07AtanDown ^ 2) 1 4 q11EdgeS001G037082P07AtanH2 q11EdgeS001G037082P07AtanH1 q11EdgeS001G037082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6b215ce3f06a4057 : q11EdgeS001G037082P07AtanH0 = N3.frac (990416829297860195125297310816136097569075780300443858049902621310061752879222969194729150304209615407673092817315490258157) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P07AtanH0_exact : hsum (-q11EdgeS001G037082P07AtanDown ^ 2) 0 6 = q11EdgeS001G037082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (117351198231 : Int) * (117351198231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13771303726251457529361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P07AtanDown ^ 2) = (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) := pow_two q11EdgeS001G037082P07AtanDown
  have hBridge8 : (q11EdgeS001G037082P07AtanDown ^ 2) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P07AtanDown ^ 2)) = N3.frac (-13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P07AtanH0 = N3.frac (990416829297860195125297310816136097569075780300443858049902621310061752879222969194729150304209615407673092817315490258157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6b215ce3f06a4057
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P07AtanH1 = N3.frac (816779697869648908202156172935853296712288712213532671458759575921640738709223086985138790503884969) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_431f13eefcda8666
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13771303726251457529361 : Int) * (816779697869648908202156172935853296712288712213532671458759575921640738709223086985138790503884969 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3749373765599611892231570405023474047860949938807194389901230958087581597260890737684310708643449695149628392192294691603 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH1) = N3.frac (-3749373765599611892231570405023474047860949938807194389901230958087581597260890737684310708643449695149628392192294691603) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3749373765599611892231570405023474047860949938807194389901230958087581597260890737684310708643449695149628392192294691603 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990416829297860195125297310816136097569075780300443858049902621310061752879222969194729150304209615407673092817315490258157 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH1)) = N3.frac (990416829297860195125297310816136097569075780300443858049902621310061752879222969194729150304209615407673092817315490258157) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990416829297860195125297310816136097569075780300443858049902621310061752879222969194729150304209615407673092817315490258157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990416829297860195125297310816136097569075780300443858049902621310061752879222969194729150304209615407673092817315490258157 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P07AtanDown ^ 2)) * q11EdgeS001G037082P07AtanH1)) = q11EdgeS001G037082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P07AtanDown ^ 2) 0 5 q11EdgeS001G037082P07AtanH1 q11EdgeS001G037082P07AtanH0 q11EdgeS001G037082P07AtanH1_exact hBridge33
theorem q11EdgeS001G037082P07AtanP0_exact : (q11EdgeS001G037082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G037082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ae422e4556837dbd : q11EdgeS001G037082P07AtanP1 = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P07AtanP1_exact : (q11EdgeS001G037082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G037082P07AtanP1 = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae422e4556837dbd
  have hBridge2 : q11EdgeS001G037082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117351198231 : Int) * (117351198231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13771303726251457529361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P07AtanDown ^ 2) = (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) := pow_two q11EdgeS001G037082P07AtanDown
  have hBridge10 : (q11EdgeS001G037082P07AtanDown ^ 2) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13771303726251457529361 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13771303726251457529361 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P07AtanP0 * (q11EdgeS001G037082P07AtanDown ^ 2)) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13771303726251457529361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13771303726251457529361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P07AtanP0 * (q11EdgeS001G037082P07AtanDown ^ 2)) = q11EdgeS001G037082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P07AtanDown ^ 2) 0 q11EdgeS001G037082P07AtanP0 q11EdgeS001G037082P07AtanP1 q11EdgeS001G037082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_03d8634ffd523f08 : q11EdgeS001G037082P07AtanP2 = N3.frac (189648806320667279098103018287244338177068321) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P07AtanP2_exact : (q11EdgeS001G037082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G037082P07AtanP2 = N3.frac (189648806320667279098103018287244338177068321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03d8634ffd523f08
  have hBridge2 : q11EdgeS001G037082P07AtanP1 = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ae422e4556837dbd
  have hBridge3 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117351198231 : Int) * (117351198231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13771303726251457529361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P07AtanDown ^ 2) = (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) := pow_two q11EdgeS001G037082P07AtanDown
  have hBridge10 : (q11EdgeS001G037082P07AtanDown ^ 2) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13771303726251457529361 : Int) * (13771303726251457529361 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (189648806320667279098103018287244338177068321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P07AtanP1 * (q11EdgeS001G037082P07AtanDown ^ 2)) = N3.frac (189648806320667279098103018287244338177068321) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (189648806320667279098103018287244338177068321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (189648806320667279098103018287244338177068321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P07AtanP1 * (q11EdgeS001G037082P07AtanDown ^ 2)) = q11EdgeS001G037082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P07AtanDown ^ 2) 1 q11EdgeS001G037082P07AtanP1 q11EdgeS001G037082P07AtanP2 q11EdgeS001G037082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6ea0ae49ee2f2632 : q11EdgeS001G037082P07AtanP3 = N3.frac (2611711313162946271733645809985897313930632479842805216544760472881) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P07AtanP3_exact : (q11EdgeS001G037082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G037082P07AtanP3 = N3.frac (2611711313162946271733645809985897313930632479842805216544760472881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ea0ae49ee2f2632
  have hBridge2 : q11EdgeS001G037082P07AtanP2 = N3.frac (189648806320667279098103018287244338177068321) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_03d8634ffd523f08
  have hBridge3 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117351198231 : Int) * (117351198231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13771303726251457529361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P07AtanDown ^ 2) = (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) := pow_two q11EdgeS001G037082P07AtanDown
  have hBridge10 : (q11EdgeS001G037082P07AtanDown ^ 2) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (189648806320667279098103018287244338177068321 : Int) * (13771303726251457529361 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2611711313162946271733645809985897313930632479842805216544760472881 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P07AtanP2 * (q11EdgeS001G037082P07AtanDown ^ 2)) = N3.frac (2611711313162946271733645809985897313930632479842805216544760472881) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2611711313162946271733645809985897313930632479842805216544760472881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2611711313162946271733645809985897313930632479842805216544760472881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P07AtanP2 * (q11EdgeS001G037082P07AtanDown ^ 2)) = q11EdgeS001G037082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P07AtanDown ^ 2) 2 q11EdgeS001G037082P07AtanP2 q11EdgeS001G037082P07AtanP3 q11EdgeS001G037082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_695fd3acac02115d : q11EdgeS001G037082P07AtanP4 = N3.frac (35966669738853969311275492450524804412422414176009486424012469179367545324186186301759041) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P07AtanP4_exact : (q11EdgeS001G037082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G037082P07AtanP4 = N3.frac (35966669738853969311275492450524804412422414176009486424012469179367545324186186301759041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_695fd3acac02115d
  have hBridge2 : q11EdgeS001G037082P07AtanP3 = N3.frac (2611711313162946271733645809985897313930632479842805216544760472881) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6ea0ae49ee2f2632
  have hBridge3 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117351198231 : Int) * (117351198231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13771303726251457529361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P07AtanDown ^ 2) = (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) := pow_two q11EdgeS001G037082P07AtanDown
  have hBridge10 : (q11EdgeS001G037082P07AtanDown ^ 2) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2611711313162946271733645809985897313930632479842805216544760472881 : Int) * (13771303726251457529361 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (35966669738853969311275492450524804412422414176009486424012469179367545324186186301759041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P07AtanP3 * (q11EdgeS001G037082P07AtanDown ^ 2)) = N3.frac (35966669738853969311275492450524804412422414176009486424012469179367545324186186301759041) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (35966669738853969311275492450524804412422414176009486424012469179367545324186186301759041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (35966669738853969311275492450524804412422414176009486424012469179367545324186186301759041 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P07AtanP3 * (q11EdgeS001G037082P07AtanDown ^ 2)) = q11EdgeS001G037082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P07AtanDown ^ 2) 3 q11EdgeS001G037082P07AtanP3 q11EdgeS001G037082P07AtanP4 q11EdgeS001G037082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8a8194ec72f4b4af : q11EdgeS001G037082P07AtanP5 = N3.frac (495307932995535204458133105186978559751451607873390151768147740734565085610540027438911487882891956058204702801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P07AtanP5_exact : (q11EdgeS001G037082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G037082P07AtanP5 = N3.frac (495307932995535204458133105186978559751451607873390151768147740734565085610540027438911487882891956058204702801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a8194ec72f4b4af
  have hBridge2 : q11EdgeS001G037082P07AtanP4 = N3.frac (35966669738853969311275492450524804412422414176009486424012469179367545324186186301759041) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_695fd3acac02115d
  have hBridge3 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117351198231 : Int) * (117351198231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13771303726251457529361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P07AtanDown ^ 2) = (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) := pow_two q11EdgeS001G037082P07AtanDown
  have hBridge10 : (q11EdgeS001G037082P07AtanDown ^ 2) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (35966669738853969311275492450524804412422414176009486424012469179367545324186186301759041 : Int) * (13771303726251457529361 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (495307932995535204458133105186978559751451607873390151768147740734565085610540027438911487882891956058204702801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P07AtanP4 * (q11EdgeS001G037082P07AtanDown ^ 2)) = N3.frac (495307932995535204458133105186978559751451607873390151768147740734565085610540027438911487882891956058204702801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (495307932995535204458133105186978559751451607873390151768147740734565085610540027438911487882891956058204702801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (495307932995535204458133105186978559751451607873390151768147740734565085610540027438911487882891956058204702801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P07AtanP4 * (q11EdgeS001G037082P07AtanDown ^ 2)) = q11EdgeS001G037082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P07AtanDown ^ 2) 4 q11EdgeS001G037082P07AtanP4 q11EdgeS001G037082P07AtanP5 q11EdgeS001G037082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_229ba6e9763e7e22 : q11EdgeS001G037082P07AtanP6 = N3.frac (6821035983303321211622421256822327909980079923999086868845592132955245397038286580464101858026659677217975196324230667405530736440161) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P07AtanP6_exact : (q11EdgeS001G037082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G037082P07AtanP6 = N3.frac (6821035983303321211622421256822327909980079923999086868845592132955245397038286580464101858026659677217975196324230667405530736440161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_229ba6e9763e7e22
  have hBridge2 : q11EdgeS001G037082P07AtanP5 = N3.frac (495307932995535204458133105186978559751451607873390151768147740734565085610540027438911487882891956058204702801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a8194ec72f4b4af
  have hBridge3 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (117351198231 : Int) * (117351198231 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13771303726251457529361 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P07AtanDown ^ 2) = (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanDown) := pow_two q11EdgeS001G037082P07AtanDown
  have hBridge10 : (q11EdgeS001G037082P07AtanDown ^ 2) = N3.frac (13771303726251457529361) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (495307932995535204458133105186978559751451607873390151768147740734565085610540027438911487882891956058204702801 : Int) * (13771303726251457529361 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (6821035983303321211622421256822327909980079923999086868845592132955245397038286580464101858026659677217975196324230667405530736440161 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P07AtanP5 * (q11EdgeS001G037082P07AtanDown ^ 2)) = N3.frac (6821035983303321211622421256822327909980079923999086868845592132955245397038286580464101858026659677217975196324230667405530736440161) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6821035983303321211622421256822327909980079923999086868845592132955245397038286580464101858026659677217975196324230667405530736440161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (6821035983303321211622421256822327909980079923999086868845592132955245397038286580464101858026659677217975196324230667405530736440161 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P07AtanP5 * (q11EdgeS001G037082P07AtanDown ^ 2)) = q11EdgeS001G037082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P07AtanDown ^ 2) 5 q11EdgeS001G037082P07AtanP5 q11EdgeS001G037082P07AtanP6 q11EdgeS001G037082P07AtanP5_exact hBridge19
def q11EdgeS001G037082P07AtanSeries : QI := ⟨((1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361 : Rat) / (5005 * 2 ^ 520)), ((1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G037082P07AtanShifted : QI := ⟨((1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361 : Rat) / (5005 * 2 ^ 520)), ((1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G037082P07AtanPositive : QI := ⟨((479857138697035420844357501586568015102251942918126419700992671816045915305256681280947364242170872243825002966283827800437684815449984801576507823816734372277131466188531173 : Rat) / (95462799072265625 * 2 ^ 520)), ((479857138697345187676222940603326029609250227465642958371963345735748407702888850308674303167302513411634283638877796179314341927844109095337970919660344455545389227743107611 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G037082P07AtanValue : QI := ⟨((1610200203345 : Rat) / 1099511627776), ((1610200203347 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_63c802a8d870f99a : q11EdgeS001G037082P07AtanSeries.lo = N3.frac (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05abdcc012898009 : q11EdgeS001G037082P07AtanSeries.hi = N3.frac (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P07AtanSeries_exact : atser q11EdgeS001G037082P07AtanRatio = q11EdgeS001G037082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082P07AtanRatio q11EdgeS001G037082P07AtanDown q11EdgeS001G037082P07AtanUp q11EdgeS001G037082P07AtanH0 q11EdgeS001G037082P07AtanP6 q11EdgeS001G037082P07AtanSeries
    q11EdgeS001G037082P07AtanDown_exact q11EdgeS001G037082P07AtanUp_exact q11EdgeS001G037082P07AtanH0_exact q11EdgeS001G037082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P07AtanDown = N3.frac (117351198231) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082P07AtanUp = N3.frac (14668899779) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G037082P07AtanH0 = N3.frac (990416829297860195125297310816136097569075780300443858049902621310061752879222969194729150304209615407673092817315490258157) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6b215ce3f06a4057
  have hBridge7 : q11EdgeS001G037082P07AtanP6 = N3.frac (6821035983303321211622421256822327909980079923999086868845592132955245397038286580464101858026659677217975196324230667405530736440161) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_229ba6e9763e7e22
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (117351198231 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 117351198231 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (117351198231 : Int) * (990416829297860195125297310816136097569075780300443858049902621310061752879222969194729150304209615407673092817315490258157 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (116226601666251680302273104604395607579303369109498391923300547603603581676981029659219066957703496531482116993649652366551931471720267 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanH0) = N3.frac (116226601666251680302273104604395607579303369109498391923300547603603581676981029659219066957703496531482116993649652366551931471720267) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (117351198231 : Int) * (6821035983303321211622421256822327909980079923999086868845592132955245397038286580464101858026659677217975196324230667405530736440161 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (800456745817412053705769858033545163710956282422440257408888180525005110439090268800629949120661958263981081860285935599275867917752748780555191 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanP6) = N3.frac (800456745817412053705769858033545163710956282422440257408888180525005110439090268800629949120661958263981081860285935599275867917752748780555191) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (800456745817412053705769858033545163710956282422440257408888180525005110439090268800629949120661958263981081860285935599275867917752748780555191 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (800456745817412053705769858033545163710956282422440257408888180525005110439090268800629949120661958263981081860285935599275867917752748780555191 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanP6) / (13 : Rat)) = N3.frac (800456745817412053705769858033545163710956282422440257408888180525005110439090268800629949120661958263981081860285935599275867917752748780555191) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((116226601666251680302273104604395607579303369109498391923300547603603581676981029659219066957703496531482116993649652366551931471720267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (800456745817412053705769858033545163710956282422440257408888180525005110439090268800629949120661958263981081860285935599275867917752748780555191 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanH0) - ((q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanP6) / (13 : Rat))) = N3.frac (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((116226601666251680302273104604395607579303369109498391923300547603603581676981029659219066957703496531482116993649652366551931471720267 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (800456745817412053705769858033545163710956282422440257408888180525005110439090268800629949120661958263981081860285935599275867917752748780555191 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1826621415845460563744724048514064680531090695886621635702934161695359840690142100777697891819544174004330062162893300030928414455593054909718798523439374245431 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanH0) + ((q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanP6) / (13 : Rat))) = N3.frac (1826621415845460563744724048514064680531090695886621635702934161695359840690142100777697891819544174004330062162893300030928414455593054909718798523439374245431) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((14668899779 : Int) * 1099511627776 - (117351198231 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G037082P07AtanUp - q11EdgeS001G037082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1826621415845460563744724048514064680531090695886621635702934161695359840690142100777697891819544174004330062162893300030928414455593054909718798523439374245431 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanH0) + ((q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P07AtanUp - q11EdgeS001G037082P07AtanDown)) = N3.frac (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082P07AtanSeries.lo = N3.frac (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63c802a8d870f99a
  have hBridge52 : q11EdgeS001G037082P07AtanSeries.hi = N3.frac (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05abdcc012898009
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanH0) - ((q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanP6) / (13 : Rat))) = q11EdgeS001G037082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanH0) + ((q11EdgeS001G037082P07AtanDown * q11EdgeS001G037082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P07AtanUp - q11EdgeS001G037082P07AtanDown)) = q11EdgeS001G037082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_77364f9c6332f4f8 : q11EdgeS001G037082P07AtanShifted.lo = N3.frac (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ad29360dbdd7863b : q11EdgeS001G037082P07AtanShifted.hi = N3.frac (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P07AtanShifted_exact : atanS q11EdgeS001G037082P07AtanReduced = q11EdgeS001G037082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082P07AtanReduced q11EdgeS001G037082P07AtanRatio q11EdgeS001G037082P07AtanIndex q11EdgeS001G037082P07AtanSeries q11EdgeS001G037082P07AtanShifted
    q11EdgeS001G037082P07AtanIndex_exact q11EdgeS001G037082P07AtanRatio_exact q11EdgeS001G037082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P07AtanSeries.lo = N3.frac (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_63c802a8d870f99a
  have hBridge5 : q11EdgeS001G037082P07AtanSeries.hi = N3.frac (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_05abdcc012898009
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082P07AtanSeries.lo) = N3.frac (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082P07AtanSeries.hi) = N3.frac (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082P07AtanShifted.lo = N3.frac (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77364f9c6332f4f8
  have hBridge17 : q11EdgeS001G037082P07AtanShifted.hi = N3.frac (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad29360dbdd7863b
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082P07AtanSeries.lo) = q11EdgeS001G037082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082P07AtanSeries.hi) = q11EdgeS001G037082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f072b65b16f3cbdf : q11EdgeS001G037082P07AtanPositive.lo = N3.frac (479857138697035420844357501586568015102251942918126419700992671816045915305256681280947364242170872243825002966283827800437684815449984801576507823816734372277131466188531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5c4033b25efb568c : q11EdgeS001G037082P07AtanPositive.hi = N3.frac (479857138697345187676222940603326029609250227465642958371963345735748407702888850308674303167302513411634283638877796179314341927844109095337970919660344455545389227743107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G037082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P07AtanPositive_exact : atanP q11EdgeS001G037082P07AtanMagnitude = q11EdgeS001G037082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082P07AtanMagnitude q11EdgeS001G037082P07AtanReduced q11EdgeS001G037082P07AtanShifted q11EdgeS001G037082P07AtanPositive
    q11EdgeS001G037082P07AtanReduced_exact q11EdgeS001G037082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P07AtanMagnitude = N3.frac (12469567115944791667) (1330880552343750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1330880552343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1330880552343749999 rfl
  have hInt7 : (1 : Int) * 1330880552343750000 < (12469567115944791667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11138686563601041666 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082P07AtanShifted.lo = N3.frac (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_77364f9c6332f4f8
  have hBridge24 : q11EdgeS001G037082P07AtanShifted.hi = N3.frac (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ad29360dbdd7863b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1826621415861084915239055589632129574666205493246893369406972342305409921273067086330490818748246306050162839478548233821191054603184772027993636391397356576311 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (479857138697035420844357501586568015102251942918126419700992671816045915305256681280947364242170872243825002966283827800437684815449984801576507823816734372277131466188531173 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P07AtanShifted.hi) = N3.frac (479857138697035420844357501586568015102251942918126419700992671816045915305256681280947364242170872243825002966283827800437684815449984801576507823816734372277131466188531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1826621415844844212050444641232711237740404866110564199365468882697154996791137846842659792312567688943507152455030034597895994285181612491422128906878346748361 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (479857138697345187676222940603326029609250227465642958371963345735748407702888850308674303167302513411634283638877796179314341927844109095337970919660344455545389227743107611 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P07AtanShifted.lo) = N3.frac (479857138697345187676222940603326029609250227465642958371963345735748407702888850308674303167302513411634283638877796179314341927844109095337970919660344455545389227743107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082P07AtanPositive.lo = N3.frac (479857138697035420844357501586568015102251942918126419700992671816045915305256681280947364242170872243825002966283827800437684815449984801576507823816734372277131466188531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f072b65b16f3cbdf
  have hBridge46 : q11EdgeS001G037082P07AtanPositive.hi = N3.frac (479857138697345187676222940603326029609250227465642958371963345735748407702888850308674303167302513411634283638877796179314341927844109095337970919660344455545389227743107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c4033b25efb568c
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (479857138697035420844357501586568015102251942918126419700992671816045915305256681280947364242170872243825002966283827800437684815449984801576507823816734372277131466188531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (479857138697035420844357501586568015102251942918126419700992671816045915305256681280947364242170872243825002966283827800437684815449984801576507823816734372277131466188531173 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P07AtanShifted.hi) = q11EdgeS001G037082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (479857138697345187676222940603326029609250227465642958371963345735748407702888850308674303167302513411634283638877796179314341927844109095337970919660344455545389227743107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (479857138697345187676222940603326029609250227465642958371963345735748407702888850308674303167302513411634283638877796179314341927844109095337970919660344455545389227743107611 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P07AtanShifted.lo) = q11EdgeS001G037082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082P07AtanValue_exact : atanI q11EdgeS001G037082P07AtanArgument = q11EdgeS001G037082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082P07AtanArgument q11EdgeS001G037082P07AtanMagnitude q11EdgeS001G037082P07AtanPositive q11EdgeS001G037082P07AtanValue
    q11EdgeS001G037082P07AtanMagnitude_exact q11EdgeS001G037082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P07AtanArgument = N3.frac (12469567115944791667) (1330880552343750000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1330880552343750000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1330880552343749999 rfl
  have hInt7 : (0 : Int) * 1330880552343750000 ≤ (12469567115944791667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12469567115944791667 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P07AtanPositive.lo = N3.frac (479857138697035420844357501586568015102251942918126419700992671816045915305256681280947364242170872243825002966283827800437684815449984801576507823816734372277131466188531173) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f072b65b16f3cbdf
  have hBridge10 : q11EdgeS001G037082P07AtanPositive.hi = N3.frac (479857138697345187676222940603326029609250227465642958371963345735748407702888850308674303167302513411634283638877796179314341927844109095337970919660344455545389227743107611) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5c4033b25efb568c
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1610200203345 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (479857138697035420844357501586568015102251942918126419700992671816045915305256681280947364242170872243825002966283827800437684815449984801576507823816734372277131466188531173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 266937024314435487171609326044983175002675578623569414841386136877312366737019806573119839422375255558833923683119504155534952120608448460718976818600114168901416527748661248 rfl
  have hInt13 : (479857138697035420844357501586568015102251942918126419700992671816045915305256681280947364242170872243825002966283827800437684815449984801576507823816734372277131466188531173 : Int) * 1099511627776 < ((1610200203345 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 60729375535968314016710962607459500134210290185341370585891329069110626283088116370695496819447750571969833398049258952487695259634679383919208793096423431098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G037082P07AtanPositive.lo) = N3.frac (1610200203345) 1099511627776 := root129_rdn_cert (1610200203345 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1610200203347 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (479857138697345187676222940603326029609250227465642958371963345735748407702888850308674303167302513411634283638877796179314341927844109095337970919660344455545389227743107611 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 279862857999415045895754510276046486345326762214875988825906404695700589494529778446531078680868013671480451180095897025383691432098010986440813789432570047319828135344603135 rfl
  have hInt17 : (479857138697345187676222940603326029609250227465642958371963345735748407702888850308674303167302513411634283638877796179314341927844109095337970919660344455545389227743107611 : Int) * 1099511627776 ≤ (1610200203347 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 47803541850988755292565778376396188791559106594034796601371061250722403525578144497284257560954992459323305901072866082638955948145116858197371822263967552680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G037082P07AtanPositive.hi) = N3.frac (1610200203347) 1099511627776 := root129_rup_cert (1610200203347 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082P07AtanValue.lo = N3.frac (1610200203345) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G037082P07AtanValue.hi = N3.frac (1610200203347) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1610200203345 : Int) * 1099511627776 = (1610200203345 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082P07AtanPositive.lo) = q11EdgeS001G037082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1610200203347 : Int) * 1099511627776 = (1610200203347 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082P07AtanPositive.hi) = q11EdgeS001G037082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082P07 : EV := ⟨⟨((-835403883485 : Rat) / 1099511627776), ((-417701941741 : Rat) / 549755813888)⟩, ⟨((271085201937 : Rat) / 1099511627776), ((542170403877 : Rat) / 2199023255552)⟩, ⟨((1610200203345 : Rat) / 1099511627776), ((1610200203347 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G037082P07AtU_exact : edge q11EdgeS001G037082P07U q11EdgeS001G037082Y = q11EdgeS001G037082P07 := by
  refine q11Edge082_exact q11EdgeS001G037082P07U q11EdgeS001G037082Y q11EdgeS001G037082P07LogArgument q11EdgeS001G037082P07AtanArgument q11EdgeS001G037082P07LogValue q11EdgeS001G037082P07AtanValue q11EdgeS001G037082P07
    q11EdgeS001G037082P07LogArgument_exact q11EdgeS001G037082P07AtanArgument_exact q11EdgeS001G037082P07LogValue_exact q11EdgeS001G037082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P07U = N3.frac (12469567115944791667) (9800211542546430625) := rfl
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
  have hInt17 : 0 < (9800211542546430625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9800211542546430624 rfl
  have hInt18 : (0 : Int) * 9800211542546430625 ≤ (12469567115944791667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12469567115944791667 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082P07LogValue.lo = N3.frac (271085201937) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G037082P07LogValue.hi = N3.frac (542170403877) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (271085201937 : Int) * (1099511627776 : Int) = (271085201937 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P07LogValue.lo) = N3.frac (271085201937) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (542170403877 : Int) * (2199023255552 : Int) = (542170403877 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P07LogValue.hi) = N3.frac (542170403877) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082P07AtanValue.lo = N3.frac (1610200203345) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G037082P07AtanValue.hi = N3.frac (1610200203347) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((271085201937 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-828426425839 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P07LogValue.lo) - (1 : Rat)) = N3.frac (-828426425839) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (9800211542546430625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10775446545694369816552407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12469567115944791667 : Int) * (-828426425839 : Int) * (10775446545694369816552407040000 : Int) = (-10330118917621671068340280683613 : Int) * 9800211542546430625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P07LogValue.lo) - (1 : Rat))) = N3.frac (-10330118917621671068340280683613) (10775446545694369816552407040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (1610200203345 : Int) * (1077544654569436981655240704 : Int) = (214298413601181216633984375 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082P07AtanValue.lo) = N3.frac (214298413601181216633984375) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10775446545694369816552407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10775446545694369816552407040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10330118917621671068340280683613 : Int) * 1077544654569436981655240704 + (214298413601181216633984375 : Int) * 10775446545694369816552407040000) * (10775446545694369816552407040000 : Int) = (-8187134781609858902000436933613 : Int) * 10775446545694369816552407040000 * 1077544654569436981655240704 := rfl
  have hBridge57 : ((q11EdgeS001G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P07AtanValue.lo)) = N3.frac (-8187134781609858902000436933613) (10775446545694369816552407040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((542170403877 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1656852851675 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1656852851675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (9800211542546430625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (862035723655549585324192563200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12469567115944791667 : Int) * (-1656852851675 : Int) * (862035723655549585324192563200 : Int) = (-826409513408237337413309079689 : Int) * 9800211542546430625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P07LogValue.hi) - (1 : Rat))) = N3.frac (-826409513408237337413309079689) (862035723655549585324192563200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (1610200203347 : Int) * (1077544654569436981655240704 : Int) = (214298413601447392744453125 : Int) * 15680338468074289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082P07AtanValue.hi) = N3.frac (214298413601447392744453125) (1077544654569436981655240704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (862035723655549585324192563200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077544654569436981655240704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (862035723655549585324192563200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-826409513408237337413309079689 : Int) * 1077544654569436981655240704 + (214298413601447392744453125 : Int) * 862035723655549585324192563200) * (862035723655549585324192563200 : Int) = (-654970782527079423217746579689 : Int) * 862035723655549585324192563200 * 1077544654569436981655240704 := rfl
  have hBridge77 : ((q11EdgeS001G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P07AtanValue.hi)) = N3.frac (-654970782527079423217746579689) (862035723655549585324192563200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10775446545694369816552407040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-835403883485 : Int) * 10775446545694369816552407040000 ≤ (-8187134781609858902000436933613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8742819539463399700394055565312 rfl
  have hInt80 : (-8187134781609858902000436933613 : Int) * 1099511627776 < ((-835403883485 : Int)+1) * 10775446545694369816552407040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2032627006230970116158351474687 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P07AtanValue.lo))) = N3.frac (-835403883485) 1099511627776 := root129_rdn_cert (-835403883485 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (862035723655549585324192563200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-835403883482 : Int)-1) * 862035723655549585324192563200 < (-654970782527079423217746579689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 854737183120981324079023783935 rfl
  have hInt84 : (-654970782527079423217746579689 : Int) * 1099511627776 ≤ (-835403883482 : Int) * 862035723655549585324192563200 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7298540534568261245168779264 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P07AtanValue.hi))) = N3.frac (-835403883482) 1099511627776 := root129_rup_cert (-835403883482 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082P07.g.lo = N3.frac (-835403883485) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-835403883485 : Int) * 1099511627776 = (-835403883485 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P07AtanValue.lo))) = q11EdgeS001G037082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082P07.g.hi = N3.frac (-417701941741) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-835403883482 : Int) * 549755813888 = (-417701941741 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P07AtanValue.hi))) = q11EdgeS001G037082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082P07.l.lo = N3.frac (271085201937) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (271085201937 : Int) * 1099511627776 = (271085201937 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P07LogValue.lo) = q11EdgeS001G037082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082P07.l.hi = N3.frac (542170403877) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (542170403877 : Int) * 2199023255552 = (542170403877 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P07LogValue.hi) = q11EdgeS001G037082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082P07.a.lo = N3.frac (1610200203345) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1610200203345 : Int) * 1099511627776 = (1610200203345 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G037082P07AtanValue.lo = q11EdgeS001G037082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082P07.a.hi = N3.frac (1610200203347) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1610200203347 : Int) * 1099511627776 = (1610200203347 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G037082P07AtanValue.hi = q11EdgeS001G037082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082P07_exact : edge (q11EdgeS001G037082X - pinnedEdge 7) q11EdgeS001G037082Y = q11EdgeS001G037082P07 := by
  rw [q11EdgeS001G037082P07U_exact]
  exact q11EdgeS001G037082P07AtU_exact

end Li2Lean.P0.Q11Data
end
