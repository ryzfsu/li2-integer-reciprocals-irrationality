/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G036.Coordinates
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
def q11EdgeS001G036082P07U : Rat := ((3117675139994496107 : Rat) / 2449830676564855625)
def q11EdgeS001G036082P07LogArgument : Rat := ((9827756030856007986796321893463155449 : Rat) / 6001670343838218251591366877094140625)
def q11EdgeS001G036082P07AtanArgument : Rat := ((3117675139994496107 : Rat) / 328417040234375000)
theorem q11EdgeS001G036082P07U_exact : q11EdgeS001G036082X - pinnedEdge 7 = q11EdgeS001G036082P07U := by
  have hBridge1 : q11EdgeS001G036082X = N3.frac (46989877209039669481) (19598645412518845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (19598645412518845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2449830676564855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((46989877209039669481 : Int) * 32 - (36 : Int) * 19598645412518845000) * (2449830676564855625 : Int) = (3117675139994496107 : Int) * 19598645412518845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G036082X - pinnedEdge 7) = N3.frac (3117675139994496107) (2449830676564855625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G036082P07U = N3.frac (3117675139994496107) (2449830676564855625) := rfl
  have hInt9 : (2449830676564855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2449830676564855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3117675139994496107 : Int) * 2449830676564855625 = (3117675139994496107 : Int) * 2449830676564855625 := rfl
  have hBridge12 : (q11EdgeS001G036082X - pinnedEdge 7) = q11EdgeS001G036082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G036082P07LogArgument_exact : q11EdgeS001G036082P07U ^ 2 + q11EdgeS001G036082Y ^ 2 = q11EdgeS001G036082P07LogArgument := by
  have hBridge1 : q11EdgeS001G036082P07U = N3.frac (3117675139994496107) (2449830676564855625) := rfl
  have hInt2 : (2449830676564855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2449830676564855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6001670343838218251591366877094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3117675139994496107 : Int) * (3117675139994496107 : Int) * (6001670343838218251591366877094140625 : Int) = (9719898278539700899241390252838155449 : Int) * 2449830676564855625 * 2449830676564855625 := rfl
  have hBridge6 : (q11EdgeS001G036082P07U * q11EdgeS001G036082P07U) = N3.frac (9719898278539700899241390252838155449) (6001670343838218251591366877094140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07U ^ 2) = (q11EdgeS001G036082P07U * q11EdgeS001G036082P07U) := pow_two q11EdgeS001G036082P07U
  have hBridge8 : (q11EdgeS001G036082P07U ^ 2) = N3.frac (9719898278539700899241390252838155449) (6001670343838218251591366877094140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt10 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (15364276080225838724073899205361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (525467264375000 : Int) * (525467264375000 : Int) * (15364276080225838724073899205361 : Int) = (276115845929746144140625000000 : Int) * 3919729082503769 * 3919729082503769 := rfl
  have hBridge14 : (q11EdgeS001G036082Y * q11EdgeS001G036082Y) = N3.frac (276115845929746144140625000000) (15364276080225838724073899205361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G036082Y ^ 2) = (q11EdgeS001G036082Y * q11EdgeS001G036082Y) := pow_two q11EdgeS001G036082Y
  have hBridge16 : (q11EdgeS001G036082Y ^ 2) = N3.frac (276115845929746144140625000000) (15364276080225838724073899205361) := hBridge15.trans hBridge14
  have hInt17 : (6001670343838218251591366877094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15364276080225838724073899205361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6001670343838218251591366877094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((9719898278539700899241390252838155449 : Int) * 15364276080225838724073899205361 + (276115845929746144140625000000 : Int) * 6001670343838218251591366877094140625) * (6001670343838218251591366877094140625 : Int) = (9827756030856007986796321893463155449 : Int) * 6001670343838218251591366877094140625 * 15364276080225838724073899205361 := rfl
  have hBridge21 : ((q11EdgeS001G036082P07U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = N3.frac (9827756030856007986796321893463155449) (6001670343838218251591366877094140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G036082P07LogArgument = N3.frac (9827756030856007986796321893463155449) (6001670343838218251591366877094140625) := rfl
  have hInt23 : (6001670343838218251591366877094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6001670343838218251591366877094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9827756030856007986796321893463155449 : Int) * 6001670343838218251591366877094140625 = (9827756030856007986796321893463155449 : Int) * 6001670343838218251591366877094140625 := rfl
  have hBridge26 : ((q11EdgeS001G036082P07U ^ 2) + (q11EdgeS001G036082Y ^ 2)) = q11EdgeS001G036082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G036082P07AtanArgument_exact : q11EdgeS001G036082P07U / q11EdgeS001G036082Y = q11EdgeS001G036082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G036082P07U = N3.frac (3117675139994496107) (2449830676564855625) := rfl
  have hBridge2 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
  have hInt3 : (2449830676564855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (328417040234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (525467264375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3117675139994496107 : Int) * 3919729082503769 * (328417040234375000 : Int) = (3117675139994496107 : Int) * 2449830676564855625 * (525467264375000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G036082P07U / q11EdgeS001G036082Y) = N3.frac (3117675139994496107) (328417040234375000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G036082P07AtanArgument = N3.frac (3117675139994496107) (328417040234375000) := rfl
  have hInt10 : (328417040234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (328417040234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3117675139994496107 : Int) * 328417040234375000 = (3117675139994496107 : Int) * 328417040234375000 := rfl
  have hBridge13 : (q11EdgeS001G036082P07U / q11EdgeS001G036082Y) = q11EdgeS001G036082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G036082P07LogK : Int := 1
def q11EdgeS001G036082P07LogDown : Rat := ((900227054453 : Rat) / 1099511627776)
def q11EdgeS001G036082P07LogUp : Rat := ((450113527227 : Rat) / 549755813888)
def q11EdgeS001G036082P07LogY : Rat := ((-199284573323 : Rat) / 1999738682229)
theorem q11EdgeS001G036082P07LogK_exact : logRed q11EdgeS001G036082P07LogArgument = q11EdgeS001G036082P07LogK := by
  have hBridge1 : q11EdgeS001G036082P07LogArgument = N3.frac (9827756030856007986796321893463155449) (6001670343838218251591366877094140625) := rfl
  have hInt2 : (6001670343838218251591366877094140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1630357705564159812042415547831482951 : Int) * 9827756030856007986796321893463155449 + (2669716404827356967160598013964677136 : Int) * 6001670343838218251591366877094140625 = 1 := rfl
  have hBridge4 : q11EdgeS001G036082P07LogArgument.num = (9827756030856007986796321893463155449 : Int) ∧ q11EdgeS001G036082P07LogArgument.den = (6001670343838218251591366877094140625 : Nat) := N3.canonical hInt2 (-1630357705564159812042415547831482951) (2669716404827356967160598013964677136) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 122 ≤ 9827756030856007986796321893463155449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (9827756030856007986796321893463155449 : Nat) < 2 ^ (122 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 9827756030856007986796321893463155449 = 122 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 122 ≤ 6001670343838218251591366877094140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6001670343838218251591366877094140625 : Nat) < 2 ^ (122 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6001670343838218251591366877094140625 = 122 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (6001670343838218251591366877094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6001670343838218251591366877094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9827756030856007986796321893463155449 : Int) * 1 * (6001670343838218251591366877094140625 : Int) = (9827756030856007986796321893463155449 : Int) * 6001670343838218251591366877094140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G036082P07LogArgument / pow2z (0 : Int)) = N3.frac (9827756030856007986796321893463155449) (6001670343838218251591366877094140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (6001670343838218251591366877094140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6001670343838218251591366877094140624 rfl
  have hInt41 : (4 : Int) * 6001670343838218251591366877094140625 < (9827756030856007986796321893463155449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5476586717215150954023498172012903846 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G036082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (122 : Int) - 122 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G036082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G036082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 9827756030856007986796321893463155449 : Int) - (Nat.log2 6001670343838218251591366877094140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G036082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G036082P07LogDown_exact : rdn (q11EdgeS001G036082P07LogArgument / pow2z q11EdgeS001G036082P07LogK) = q11EdgeS001G036082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G036082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P07LogArgument = N3.frac (9827756030856007986796321893463155449) (6001670343838218251591366877094140625) := rfl
  have hInt10 : (6001670343838218251591366877094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12003340687676436503182733754188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9827756030856007986796321893463155449 : Int) * 1 * (12003340687676436503182733754188281250 : Int) = (9827756030856007986796321893463155449 : Int) * 6001670343838218251591366877094140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P07LogArgument / pow2z q11EdgeS001G036082P07LogK) = N3.frac (9827756030856007986796321893463155449) (12003340687676436503182733754188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12003340687676436503182733754188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900227054453 : Int) * 12003340687676436503182733754188281250 ≤ (9827756030856007986796321893463155449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9084354236000833310285519953085245174 rfl
  have hInt18 : (9827756030856007986796321893463155449 : Int) * 1099511627776 < ((900227054453 : Int)+1) * 12003340687676436503182733754188281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2918986451675603192897213801103036075 rfl
  have hBridge19 : (rdn (q11EdgeS001G036082P07LogArgument / pow2z q11EdgeS001G036082P07LogK)) = N3.frac (900227054453) 1099511627776 := root129_rdn_cert (900227054453 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P07LogDown = N3.frac (900227054453) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900227054453 : Int) * 1099511627776 = (900227054453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G036082P07LogArgument / pow2z q11EdgeS001G036082P07LogK)) = q11EdgeS001G036082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P07LogUp_exact : rup (q11EdgeS001G036082P07LogArgument / pow2z q11EdgeS001G036082P07LogK) = q11EdgeS001G036082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G036082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G036082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G036082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P07LogArgument = N3.frac (9827756030856007986796321893463155449) (6001670343838218251591366877094140625) := rfl
  have hInt10 : (6001670343838218251591366877094140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12003340687676436503182733754188281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9827756030856007986796321893463155449 : Int) * 1 * (12003340687676436503182733754188281250 : Int) = (9827756030856007986796321893463155449 : Int) * 6001670343838218251591366877094140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P07LogArgument / pow2z q11EdgeS001G036082P07LogK) = N3.frac (9827756030856007986796321893463155449) (12003340687676436503182733754188281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12003340687676436503182733754188281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900227054454 : Int)-1) * 12003340687676436503182733754188281250 < (9827756030856007986796321893463155449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9084354236000833310285519953085245173 rfl
  have hInt18 : (9827756030856007986796321893463155449 : Int) * 1099511627776 ≤ (900227054454 : Int) * 12003340687676436503182733754188281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2918986451675603192897213801103036076 rfl
  have hBridge19 : (rup (q11EdgeS001G036082P07LogArgument / pow2z q11EdgeS001G036082P07LogK)) = N3.frac (900227054454) 1099511627776 := root129_rup_cert (900227054454 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G036082P07LogUp = N3.frac (450113527227) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900227054454 : Int) * 549755813888 = (450113527227 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G036082P07LogArgument / pow2z q11EdgeS001G036082P07LogK)) = q11EdgeS001G036082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G036082P07LogY_exact : logCoordinate q11EdgeS001G036082P07LogDown = q11EdgeS001G036082P07LogY := by
  have hBridge1 : q11EdgeS001G036082P07LogDown = N3.frac (900227054453) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((900227054453 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-199284573323 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G036082P07LogDown - (1 : Rat)) = N3.frac (-199284573323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((900227054453 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1999738682229 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G036082P07LogDown + (1 : Rat)) = N3.frac (1999738682229) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-199284573323 : Int) * 1099511627776 * (1999738682229 : Int) = (-199284573323 : Int) * 1099511627776 * (1999738682229 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G036082P07LogDown - (1 : Rat)) / (q11EdgeS001G036082P07LogDown + (1 : Rat))) = N3.frac (-199284573323) (1999738682229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G036082P07LogDown = ((q11EdgeS001G036082P07LogDown - (1 : Rat)) / (q11EdgeS001G036082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G036082P07LogDown = N3.frac (-199284573323) (1999738682229) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hInt23 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-199284573323 : Int) * 1999738682229 = (-199284573323 : Int) * 1999738682229 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G036082P07LogDown = q11EdgeS001G036082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G036082P07LogH0 : Rat := ((11970800014592977985823897754340894572229754464991112494838854173727885911478372564202271112038150127076525989731519308149164 : Rat) / 11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345)
def q11EdgeS001G036082P07LogH1 : Rat := ((1000483797780293584170481292599980723404499937414444918822247109061192816359502666755561146543572811 : Rat) / 2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545)
def q11EdgeS001G036082P07LogH2 : Rat := ((150283039437267876804235480252667761585052042099091033452565817065214838624 : Rat) / 746081506029856842449240210087376034017372405945683203419503185992429284745)
def q11EdgeS001G036082P07LogH3 : Rat := ((5372055534685480207298101168038347765794951816615 : Rat) / 37313825430169648329782011252194671173720776117789)
def q11EdgeS001G036082P07LogH4 : Rat := ((149312901817217250214996 : Rat) / 1332984932400992480136147)
def q11EdgeS001G036082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P07LogP1 : Rat := ((39714341164530163262329 : Rat) / 3998954797202977440408441)
def q11EdgeS001G036082P07LogP2 : Rat := ((1577228894132695044241787343506635328070504241 : Rat) / 15991639470072706427049433393797716217308904050481)
def q11EdgeS001G036082P07LogP3 : Rat := ((62638606396140477689743366836835892481026411612770858241328590037289 : Rat) / 63949843373987729352792018007489374344346206223915703150243130227922510121)
def q11EdgeS001G036082P07LogP4 : Rat := ((2487650984487044151755118615530666940736910413890014567668243637852350788533822943998986081 : Rat) / 255732532940787270837058075627317518293029809866492996195914362358785064854292782413157568196331361)
def q11EdgeS001G036082P07LogP5 : Rat := ((98795419896197804142205369978601010025215926015378713445638735560933054048854064876417386869669911817971222642649 : Rat) / 1022662839404429708635879920203410973030164951227179651844065369873316471781104240324116545914425877723217964359173617418201)
def q11EdgeS001G036082P07LogP6 : Rat := ((3923595011250610762246528057070121679960967076935356246332450592505236907102796667447939353382358938045386091957153417309903586410469521 : Rat) / 4089582467557562291941904032921448999336655826472574411335846493832058339276542741289554728196444058995773026710538199221142814020108079857347434641)
theorem q11EdgeS001G036082P07LogH6_exact : hsum (q11EdgeS001G036082P07LogY ^ 2) 6 0 = q11EdgeS001G036082P07LogH6 := by
  have hBridge1 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hInt2 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199284573323 : Int) * (-199284573323 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1999738682229 * 1999738682229 := rfl
  have hBridge6 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07LogY ^ 2) = (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) := pow_two q11EdgeS001G036082P07LogY
  have hBridge8 : (q11EdgeS001G036082P07LogY ^ 2) = N3.frac (39714341164530163262329) (3998954797202977440408441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G036082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G036082P07LogH5_exact : hsum (q11EdgeS001G036082P07LogY ^ 2) 5 1 = q11EdgeS001G036082P07LogH5 := by
  have hBridge1 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hInt2 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199284573323 : Int) * (-199284573323 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1999738682229 * 1999738682229 := rfl
  have hBridge6 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07LogY ^ 2) = (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) := pow_two q11EdgeS001G036082P07LogY
  have hBridge8 : (q11EdgeS001G036082P07LogY ^ 2) = N3.frac (39714341164530163262329) (3998954797202977440408441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39714341164530163262329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3998954797202977440408441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH6)) = q11EdgeS001G036082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P07LogY ^ 2) 5 0 q11EdgeS001G036082P07LogH6 q11EdgeS001G036082P07LogH5 q11EdgeS001G036082P07LogH6_exact hBridge32
theorem q11EdgeS001G036082P07LogH4_exact : hsum (q11EdgeS001G036082P07LogY ^ 2) 4 2 = q11EdgeS001G036082P07LogH4 := by
  have hBridge1 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hInt2 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199284573323 : Int) * (-199284573323 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1999738682229 * 1999738682229 := rfl
  have hBridge6 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07LogY ^ 2) = (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) := pow_two q11EdgeS001G036082P07LogY
  have hBridge8 : (q11EdgeS001G036082P07LogY ^ 2) = N3.frac (39714341164530163262329) (3998954797202977440408441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P07LogH4 = N3.frac (149312901817217250214996) (1332984932400992480136147) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39714341164530163262329 : Int) * (1 : Int) * (3998954797202977440408441 : Int) = (3610394651320923932939 : Int) * 3998954797202977440408441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH5) = N3.frac (3610394651320923932939) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1332984932400992480136147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3998954797202977440408441 + (3610394651320923932939 : Int) * 9) * (1332984932400992480136147 : Int) = (149312901817217250214996 : Int) * 9 * 3998954797202977440408441 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH5)) = N3.frac (149312901817217250214996) (1332984932400992480136147) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1332984932400992480136147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1332984932400992480136147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (149312901817217250214996 : Int) * 1332984932400992480136147 = (149312901817217250214996 : Int) * 1332984932400992480136147 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH5)) = q11EdgeS001G036082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P07LogY ^ 2) 4 1 q11EdgeS001G036082P07LogH5 q11EdgeS001G036082P07LogH4 q11EdgeS001G036082P07LogH5_exact hBridge32
theorem q11EdgeS001G036082P07LogH3_exact : hsum (q11EdgeS001G036082P07LogY ^ 2) 3 3 = q11EdgeS001G036082P07LogH3 := by
  have hBridge1 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hInt2 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199284573323 : Int) * (-199284573323 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1999738682229 * 1999738682229 := rfl
  have hBridge6 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07LogY ^ 2) = (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) := pow_two q11EdgeS001G036082P07LogY
  have hBridge8 : (q11EdgeS001G036082P07LogY ^ 2) = N3.frac (39714341164530163262329) (3998954797202977440408441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P07LogH3 = N3.frac (5372055534685480207298101168038347765794951816615) (37313825430169648329782011252194671173720776117789) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P07LogH4 = N3.frac (149312901817217250214996) (1332984932400992480136147) := rfl
  have hInt19 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1332984932400992480136147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5330546490024235475683144464599238739102968016827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39714341164530163262329 : Int) * (149312901817217250214996 : Int) * (5330546490024235475683144464599238739102968016827 : Int) = (5929863523034961659279529062729860955997685684 : Int) * 3998954797202977440408441 * 1332984932400992480136147 := rfl
  have hBridge23 : ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH4) = N3.frac (5929863523034961659279529062729860955997685684) (5330546490024235475683144464599238739102968016827) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5330546490024235475683144464599238739102968016827 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37313825430169648329782011252194671173720776117789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5330546490024235475683144464599238739102968016827 + (5929863523034961659279529062729860955997685684 : Int) * 7) * (37313825430169648329782011252194671173720776117789 : Int) = (5372055534685480207298101168038347765794951816615 : Int) * 7 * 5330546490024235475683144464599238739102968016827 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH4)) = N3.frac (5372055534685480207298101168038347765794951816615) (37313825430169648329782011252194671173720776117789) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37313825430169648329782011252194671173720776117789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37313825430169648329782011252194671173720776117789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5372055534685480207298101168038347765794951816615 : Int) * 37313825430169648329782011252194671173720776117789 = (5372055534685480207298101168038347765794951816615 : Int) * 37313825430169648329782011252194671173720776117789 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH4)) = q11EdgeS001G036082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P07LogY ^ 2) 3 2 q11EdgeS001G036082P07LogH4 q11EdgeS001G036082P07LogH3 q11EdgeS001G036082P07LogH4_exact hBridge32
theorem q11EdgeS001G036082P07LogH2_exact : hsum (q11EdgeS001G036082P07LogY ^ 2) 2 4 = q11EdgeS001G036082P07LogH2 := by
  have hBridge1 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hInt2 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199284573323 : Int) * (-199284573323 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1999738682229 * 1999738682229 := rfl
  have hBridge6 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07LogY ^ 2) = (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) := pow_two q11EdgeS001G036082P07LogY
  have hBridge8 : (q11EdgeS001G036082P07LogY ^ 2) = N3.frac (39714341164530163262329) (3998954797202977440408441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P07LogH2 = N3.frac (150283039437267876804235480252667761585052042099091033452565817065214838624) (746081506029856842449240210087376034017372405945683203419503185992429284745) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P07LogH3 = N3.frac (5372055534685480207298101168038347765794951816615) (37313825430169648329782011252194671173720776117789) := rfl
  have hInt19 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37313825430169648329782011252194671173720776117789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (149216301205971368489848042017475206803474481189136640683900637198485856949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39714341164530163262329 : Int) * (5372055534685480207298101168038347765794951816615 : Int) * (149216301205971368489848042017475206803474481189136640683900637198485856949 : Int) = (213347646259301662877487647038510956315512181990878553733035973345796335 : Int) * 3998954797202977440408441 * 37313825430169648329782011252194671173720776117789 := rfl
  have hBridge23 : ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH3) = N3.frac (213347646259301662877487647038510956315512181990878553733035973345796335) (149216301205971368489848042017475206803474481189136640683900637198485856949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (149216301205971368489848042017475206803474481189136640683900637198485856949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (746081506029856842449240210087376034017372405945683203419503185992429284745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 149216301205971368489848042017475206803474481189136640683900637198485856949 + (213347646259301662877487647038510956315512181990878553733035973345796335 : Int) * 5) * (746081506029856842449240210087376034017372405945683203419503185992429284745 : Int) = (150283039437267876804235480252667761585052042099091033452565817065214838624 : Int) * 5 * 149216301205971368489848042017475206803474481189136640683900637198485856949 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH3)) = N3.frac (150283039437267876804235480252667761585052042099091033452565817065214838624) (746081506029856842449240210087376034017372405945683203419503185992429284745) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (746081506029856842449240210087376034017372405945683203419503185992429284745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (746081506029856842449240210087376034017372405945683203419503185992429284745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (150283039437267876804235480252667761585052042099091033452565817065214838624 : Int) * 746081506029856842449240210087376034017372405945683203419503185992429284745 = (150283039437267876804235480252667761585052042099091033452565817065214838624 : Int) * 746081506029856842449240210087376034017372405945683203419503185992429284745 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH3)) = q11EdgeS001G036082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P07LogY ^ 2) 2 3 q11EdgeS001G036082P07LogH3 q11EdgeS001G036082P07LogH2 q11EdgeS001G036082P07LogH3_exact hBridge32
theorem q11EdgeS001G036082P07LogH1_exact : hsum (q11EdgeS001G036082P07LogY ^ 2) 1 5 = q11EdgeS001G036082P07LogH1 := by
  have hBridge1 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hInt2 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199284573323 : Int) * (-199284573323 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1999738682229 * 1999738682229 := rfl
  have hBridge6 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07LogY ^ 2) = (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) := pow_two q11EdgeS001G036082P07LogY
  have hBridge8 : (q11EdgeS001G036082P07LogY ^ 2) = N3.frac (39714341164530163262329) (3998954797202977440408441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P07LogH1 = N3.frac (1000483797780293584170481292599980723404499937414444918822247109061192816359502666755561146543572811) (2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P07LogH2 = N3.frac (150283039437267876804235480252667761585052042099091033452565817065214838624) (746081506029856842449240210087376034017372405945683203419503185992429284745) := rfl
  have hInt19 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (746081506029856842449240210087376034017372405945683203419503185992429284745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39714341164530163262329 : Int) * (150283039437267876804235480252667761585052042099091033452565817065214838624 : Int) * (2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545 : Int) = (5968391899454197581922109604857041153828454600305489171469033221473119703919624037726159113395296 : Int) * 3998954797202977440408441 * 746081506029856842449240210087376034017372405945683203419503185992429284745 := rfl
  have hBridge23 : ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH2) = N3.frac (5968391899454197581922109604857041153828454600305489171469033221473119703919624037726159113395296) (2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545 + (5968391899454197581922109604857041153828454600305489171469033221473119703919624037726159113395296 : Int) * 3) * (2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545 : Int) = (1000483797780293584170481292599980723404499937414444918822247109061192816359502666755561146543572811 : Int) * 3 * 2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH2)) = N3.frac (1000483797780293584170481292599980723404499937414444918822247109061192816359502666755561146543572811) (2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1000483797780293584170481292599980723404499937414444918822247109061192816359502666755561146543572811 : Int) * 2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545 = (1000483797780293584170481292599980723404499937414444918822247109061192816359502666755561146543572811 : Int) * 2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH2)) = q11EdgeS001G036082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P07LogY ^ 2) 1 4 q11EdgeS001G036082P07LogH2 q11EdgeS001G036082P07LogH1 q11EdgeS001G036082P07LogH2_exact hBridge32
theorem q11EdgeS001G036082P07LogH0_exact : hsum (q11EdgeS001G036082P07LogY ^ 2) 0 6 = q11EdgeS001G036082P07LogH0 := by
  have hBridge1 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hInt2 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-199284573323 : Int) * (-199284573323 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1999738682229 * 1999738682229 := rfl
  have hBridge6 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07LogY ^ 2) = (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) := pow_two q11EdgeS001G036082P07LogY
  have hBridge8 : (q11EdgeS001G036082P07LogY ^ 2) = N3.frac (39714341164530163262329) (3998954797202977440408441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G036082P07LogH0 = N3.frac (11970800014592977985823897754340894572229754464991112494838854173727885911478372564202271112038150127076525989731519308149164) (11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G036082P07LogH1 = N3.frac (1000483797780293584170481292599980723404499937414444918822247109061192816359502666755561146543572811) (2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545) := rfl
  have hInt19 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (39714341164530163262329 : Int) * (1000483797780293584170481292599980723404499937414444918822247109061192816359502666755561146543572811 : Int) * (11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345 : Int) = (39733554874631385071965351967766553544496700674016556658091525205860407365489760420911409703181553638983072207827104936819 : Int) * 3998954797202977440408441 * 2983546217642518159765677548985371046752014448442418288952334227519159089966749128153504962290532545 := rfl
  have hBridge23 : ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH1) = N3.frac (39733554874631385071965351967766553544496700674016556658091525205860407365489760420911409703181553638983072207827104936819) (11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345 + (39733554874631385071965351967766553544496700674016556658091525205860407365489760420911409703181553638983072207827104936819 : Int) * 1) * (11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345 : Int) = (11970800014592977985823897754340894572229754464991112494838854173727885911478372564202271112038150127076525989731519308149164 : Int) * 1 * 11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH1)) = N3.frac (11970800014592977985823897754340894572229754464991112494838854173727885911478372564202271112038150127076525989731519308149164) (11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11970800014592977985823897754340894572229754464991112494838854173727885911478372564202271112038150127076525989731519308149164 : Int) * 11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345 = (11970800014592977985823897754340894572229754464991112494838854173727885911478372564202271112038150127076525989731519308149164 : Int) * 11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G036082P07LogY ^ 2) * q11EdgeS001G036082P07LogH1)) = q11EdgeS001G036082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G036082P07LogY ^ 2) 0 5 q11EdgeS001G036082P07LogH1 q11EdgeS001G036082P07LogH0 q11EdgeS001G036082P07LogH1_exact hBridge32
theorem q11EdgeS001G036082P07LogP0_exact : (q11EdgeS001G036082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P07LogP0 := by
  have hBridge1 : q11EdgeS001G036082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G036082P07LogP1_exact : (q11EdgeS001G036082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P07LogP1 := by
  have hBridge1 : q11EdgeS001G036082P07LogP1 = N3.frac (39714341164530163262329) (3998954797202977440408441) := rfl
  have hBridge2 : q11EdgeS001G036082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hInt4 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199284573323 : Int) * (-199284573323 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1999738682229 * 1999738682229 := rfl
  have hBridge8 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P07LogY ^ 2) = (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) := pow_two q11EdgeS001G036082P07LogY
  have hBridge10 : (q11EdgeS001G036082P07LogY ^ 2) = N3.frac (39714341164530163262329) (3998954797202977440408441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (39714341164530163262329 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1 * 3998954797202977440408441 := rfl
  have hBridge15 : (q11EdgeS001G036082P07LogP0 * (q11EdgeS001G036082P07LogY ^ 2)) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39714341164530163262329 : Int) * 3998954797202977440408441 = (39714341164530163262329 : Int) * 3998954797202977440408441 := rfl
  have hBridge19 : (q11EdgeS001G036082P07LogP0 * (q11EdgeS001G036082P07LogY ^ 2)) = q11EdgeS001G036082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P07LogY ^ 2) 0 q11EdgeS001G036082P07LogP0 q11EdgeS001G036082P07LogP1 q11EdgeS001G036082P07LogP0_exact hBridge19
theorem q11EdgeS001G036082P07LogP2_exact : (q11EdgeS001G036082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P07LogP2 := by
  have hBridge1 : q11EdgeS001G036082P07LogP2 = N3.frac (1577228894132695044241787343506635328070504241) (15991639470072706427049433393797716217308904050481) := rfl
  have hBridge2 : q11EdgeS001G036082P07LogP1 = N3.frac (39714341164530163262329) (3998954797202977440408441) := rfl
  have hBridge3 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hInt4 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199284573323 : Int) * (-199284573323 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1999738682229 * 1999738682229 := rfl
  have hBridge8 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P07LogY ^ 2) = (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) := pow_two q11EdgeS001G036082P07LogY
  have hBridge10 : (q11EdgeS001G036082P07LogY ^ 2) = N3.frac (39714341164530163262329) (3998954797202977440408441) := hBridge9.trans hBridge8
  have hInt11 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15991639470072706427049433393797716217308904050481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39714341164530163262329 : Int) * (39714341164530163262329 : Int) * (15991639470072706427049433393797716217308904050481 : Int) = (1577228894132695044241787343506635328070504241 : Int) * 3998954797202977440408441 * 3998954797202977440408441 := rfl
  have hBridge15 : (q11EdgeS001G036082P07LogP1 * (q11EdgeS001G036082P07LogY ^ 2)) = N3.frac (1577228894132695044241787343506635328070504241) (15991639470072706427049433393797716217308904050481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15991639470072706427049433393797716217308904050481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15991639470072706427049433393797716217308904050481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1577228894132695044241787343506635328070504241 : Int) * 15991639470072706427049433393797716217308904050481 = (1577228894132695044241787343506635328070504241 : Int) * 15991639470072706427049433393797716217308904050481 := rfl
  have hBridge19 : (q11EdgeS001G036082P07LogP1 * (q11EdgeS001G036082P07LogY ^ 2)) = q11EdgeS001G036082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P07LogY ^ 2) 1 q11EdgeS001G036082P07LogP1 q11EdgeS001G036082P07LogP2 q11EdgeS001G036082P07LogP1_exact hBridge19
theorem q11EdgeS001G036082P07LogP3_exact : (q11EdgeS001G036082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P07LogP3 := by
  have hBridge1 : q11EdgeS001G036082P07LogP3 = N3.frac (62638606396140477689743366836835892481026411612770858241328590037289) (63949843373987729352792018007489374344346206223915703150243130227922510121) := rfl
  have hBridge2 : q11EdgeS001G036082P07LogP2 = N3.frac (1577228894132695044241787343506635328070504241) (15991639470072706427049433393797716217308904050481) := rfl
  have hBridge3 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hInt4 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199284573323 : Int) * (-199284573323 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1999738682229 * 1999738682229 := rfl
  have hBridge8 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P07LogY ^ 2) = (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) := pow_two q11EdgeS001G036082P07LogY
  have hBridge10 : (q11EdgeS001G036082P07LogY ^ 2) = N3.frac (39714341164530163262329) (3998954797202977440408441) := hBridge9.trans hBridge8
  have hInt11 : (15991639470072706427049433393797716217308904050481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63949843373987729352792018007489374344346206223915703150243130227922510121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1577228894132695044241787343506635328070504241 : Int) * (39714341164530163262329 : Int) * (63949843373987729352792018007489374344346206223915703150243130227922510121 : Int) = (62638606396140477689743366836835892481026411612770858241328590037289 : Int) * 15991639470072706427049433393797716217308904050481 * 3998954797202977440408441 := rfl
  have hBridge15 : (q11EdgeS001G036082P07LogP2 * (q11EdgeS001G036082P07LogY ^ 2)) = N3.frac (62638606396140477689743366836835892481026411612770858241328590037289) (63949843373987729352792018007489374344346206223915703150243130227922510121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63949843373987729352792018007489374344346206223915703150243130227922510121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63949843373987729352792018007489374344346206223915703150243130227922510121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62638606396140477689743366836835892481026411612770858241328590037289 : Int) * 63949843373987729352792018007489374344346206223915703150243130227922510121 = (62638606396140477689743366836835892481026411612770858241328590037289 : Int) * 63949843373987729352792018007489374344346206223915703150243130227922510121 := rfl
  have hBridge19 : (q11EdgeS001G036082P07LogP2 * (q11EdgeS001G036082P07LogY ^ 2)) = q11EdgeS001G036082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P07LogY ^ 2) 2 q11EdgeS001G036082P07LogP2 q11EdgeS001G036082P07LogP3 q11EdgeS001G036082P07LogP2_exact hBridge19
theorem q11EdgeS001G036082P07LogP4_exact : (q11EdgeS001G036082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P07LogP4 := by
  have hBridge1 : q11EdgeS001G036082P07LogP4 = N3.frac (2487650984487044151755118615530666940736910413890014567668243637852350788533822943998986081) (255732532940787270837058075627317518293029809866492996195914362358785064854292782413157568196331361) := rfl
  have hBridge2 : q11EdgeS001G036082P07LogP3 = N3.frac (62638606396140477689743366836835892481026411612770858241328590037289) (63949843373987729352792018007489374344346206223915703150243130227922510121) := rfl
  have hBridge3 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hInt4 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199284573323 : Int) * (-199284573323 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1999738682229 * 1999738682229 := rfl
  have hBridge8 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P07LogY ^ 2) = (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) := pow_two q11EdgeS001G036082P07LogY
  have hBridge10 : (q11EdgeS001G036082P07LogY ^ 2) = N3.frac (39714341164530163262329) (3998954797202977440408441) := hBridge9.trans hBridge8
  have hInt11 : (63949843373987729352792018007489374344346206223915703150243130227922510121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (255732532940787270837058075627317518293029809866492996195914362358785064854292782413157568196331361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (62638606396140477689743366836835892481026411612770858241328590037289 : Int) * (39714341164530163262329 : Int) * (255732532940787270837058075627317518293029809866492996195914362358785064854292782413157568196331361 : Int) = (2487650984487044151755118615530666940736910413890014567668243637852350788533822943998986081 : Int) * 63949843373987729352792018007489374344346206223915703150243130227922510121 * 3998954797202977440408441 := rfl
  have hBridge15 : (q11EdgeS001G036082P07LogP3 * (q11EdgeS001G036082P07LogY ^ 2)) = N3.frac (2487650984487044151755118615530666940736910413890014567668243637852350788533822943998986081) (255732532940787270837058075627317518293029809866492996195914362358785064854292782413157568196331361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (255732532940787270837058075627317518293029809866492996195914362358785064854292782413157568196331361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (255732532940787270837058075627317518293029809866492996195914362358785064854292782413157568196331361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2487650984487044151755118615530666940736910413890014567668243637852350788533822943998986081 : Int) * 255732532940787270837058075627317518293029809866492996195914362358785064854292782413157568196331361 = (2487650984487044151755118615530666940736910413890014567668243637852350788533822943998986081 : Int) * 255732532940787270837058075627317518293029809866492996195914362358785064854292782413157568196331361 := rfl
  have hBridge19 : (q11EdgeS001G036082P07LogP3 * (q11EdgeS001G036082P07LogY ^ 2)) = q11EdgeS001G036082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P07LogY ^ 2) 3 q11EdgeS001G036082P07LogP3 q11EdgeS001G036082P07LogP4 q11EdgeS001G036082P07LogP3_exact hBridge19
theorem q11EdgeS001G036082P07LogP5_exact : (q11EdgeS001G036082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P07LogP5 := by
  have hBridge1 : q11EdgeS001G036082P07LogP5 = N3.frac (98795419896197804142205369978601010025215926015378713445638735560933054048854064876417386869669911817971222642649) (1022662839404429708635879920203410973030164951227179651844065369873316471781104240324116545914425877723217964359173617418201) := rfl
  have hBridge2 : q11EdgeS001G036082P07LogP4 = N3.frac (2487650984487044151755118615530666940736910413890014567668243637852350788533822943998986081) (255732532940787270837058075627317518293029809866492996195914362358785064854292782413157568196331361) := rfl
  have hBridge3 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hInt4 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199284573323 : Int) * (-199284573323 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1999738682229 * 1999738682229 := rfl
  have hBridge8 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P07LogY ^ 2) = (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) := pow_two q11EdgeS001G036082P07LogY
  have hBridge10 : (q11EdgeS001G036082P07LogY ^ 2) = N3.frac (39714341164530163262329) (3998954797202977440408441) := hBridge9.trans hBridge8
  have hInt11 : (255732532940787270837058075627317518293029809866492996195914362358785064854292782413157568196331361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1022662839404429708635879920203410973030164951227179651844065369873316471781104240324116545914425877723217964359173617418201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2487650984487044151755118615530666940736910413890014567668243637852350788533822943998986081 : Int) * (39714341164530163262329 : Int) * (1022662839404429708635879920203410973030164951227179651844065369873316471781104240324116545914425877723217964359173617418201 : Int) = (98795419896197804142205369978601010025215926015378713445638735560933054048854064876417386869669911817971222642649 : Int) * 255732532940787270837058075627317518293029809866492996195914362358785064854292782413157568196331361 * 3998954797202977440408441 := rfl
  have hBridge15 : (q11EdgeS001G036082P07LogP4 * (q11EdgeS001G036082P07LogY ^ 2)) = N3.frac (98795419896197804142205369978601010025215926015378713445638735560933054048854064876417386869669911817971222642649) (1022662839404429708635879920203410973030164951227179651844065369873316471781104240324116545914425877723217964359173617418201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1022662839404429708635879920203410973030164951227179651844065369873316471781104240324116545914425877723217964359173617418201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1022662839404429708635879920203410973030164951227179651844065369873316471781104240324116545914425877723217964359173617418201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98795419896197804142205369978601010025215926015378713445638735560933054048854064876417386869669911817971222642649 : Int) * 1022662839404429708635879920203410973030164951227179651844065369873316471781104240324116545914425877723217964359173617418201 = (98795419896197804142205369978601010025215926015378713445638735560933054048854064876417386869669911817971222642649 : Int) * 1022662839404429708635879920203410973030164951227179651844065369873316471781104240324116545914425877723217964359173617418201 := rfl
  have hBridge19 : (q11EdgeS001G036082P07LogP4 * (q11EdgeS001G036082P07LogY ^ 2)) = q11EdgeS001G036082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P07LogY ^ 2) 4 q11EdgeS001G036082P07LogP4 q11EdgeS001G036082P07LogP5 q11EdgeS001G036082P07LogP4_exact hBridge19
theorem q11EdgeS001G036082P07LogP6_exact : (q11EdgeS001G036082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P07LogP6 := by
  have hBridge1 : q11EdgeS001G036082P07LogP6 = N3.frac (3923595011250610762246528057070121679960967076935356246332450592505236907102796667447939353382358938045386091957153417309903586410469521) (4089582467557562291941904032921448999336655826472574411335846493832058339276542741289554728196444058995773026710538199221142814020108079857347434641) := rfl
  have hBridge2 : q11EdgeS001G036082P07LogP5 = N3.frac (98795419896197804142205369978601010025215926015378713445638735560933054048854064876417386869669911817971222642649) (1022662839404429708635879920203410973030164951227179651844065369873316471781104240324116545914425877723217964359173617418201) := rfl
  have hBridge3 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hInt4 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-199284573323 : Int) * (-199284573323 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1999738682229 * 1999738682229 := rfl
  have hBridge8 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P07LogY ^ 2) = (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) := pow_two q11EdgeS001G036082P07LogY
  have hBridge10 : (q11EdgeS001G036082P07LogY ^ 2) = N3.frac (39714341164530163262329) (3998954797202977440408441) := hBridge9.trans hBridge8
  have hInt11 : (1022662839404429708635879920203410973030164951227179651844065369873316471781104240324116545914425877723217964359173617418201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4089582467557562291941904032921448999336655826472574411335846493832058339276542741289554728196444058995773026710538199221142814020108079857347434641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98795419896197804142205369978601010025215926015378713445638735560933054048854064876417386869669911817971222642649 : Int) * (39714341164530163262329 : Int) * (4089582467557562291941904032921448999336655826472574411335846493832058339276542741289554728196444058995773026710538199221142814020108079857347434641 : Int) = (3923595011250610762246528057070121679960967076935356246332450592505236907102796667447939353382358938045386091957153417309903586410469521 : Int) * 1022662839404429708635879920203410973030164951227179651844065369873316471781104240324116545914425877723217964359173617418201 * 3998954797202977440408441 := rfl
  have hBridge15 : (q11EdgeS001G036082P07LogP5 * (q11EdgeS001G036082P07LogY ^ 2)) = N3.frac (3923595011250610762246528057070121679960967076935356246332450592505236907102796667447939353382358938045386091957153417309903586410469521) (4089582467557562291941904032921448999336655826472574411335846493832058339276542741289554728196444058995773026710538199221142814020108079857347434641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4089582467557562291941904032921448999336655826472574411335846493832058339276542741289554728196444058995773026710538199221142814020108079857347434641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4089582467557562291941904032921448999336655826472574411335846493832058339276542741289554728196444058995773026710538199221142814020108079857347434641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3923595011250610762246528057070121679960967076935356246332450592505236907102796667447939353382358938045386091957153417309903586410469521 : Int) * 4089582467557562291941904032921448999336655826472574411335846493832058339276542741289554728196444058995773026710538199221142814020108079857347434641 = (3923595011250610762246528057070121679960967076935356246332450592505236907102796667447939353382358938045386091957153417309903586410469521 : Int) * 4089582467557562291941904032921448999336655826472574411335846493832058339276542741289554728196444058995773026710538199221142814020108079857347434641 := rfl
  have hBridge19 : (q11EdgeS001G036082P07LogP5 * (q11EdgeS001G036082P07LogY ^ 2)) = q11EdgeS001G036082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P07LogY ^ 2) 5 q11EdgeS001G036082P07LogP5 q11EdgeS001G036082P07LogP6 q11EdgeS001G036082P07LogP5_exact hBridge19
def q11EdgeS001G036082P07LogPositive : QI := ⟨((135562309593 : Rat) / 274877906944), ((542249238375 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G036082P07LogPositive_exact : logPos q11EdgeS001G036082P07LogArgument q11EdgeS001G036082P07LogK = q11EdgeS001G036082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G036082P07LogArgument q11EdgeS001G036082P07LogK q11EdgeS001G036082P07LogDown q11EdgeS001G036082P07LogUp q11EdgeS001G036082P07LogY q11EdgeS001G036082P07LogH0 q11EdgeS001G036082P07LogP6 q11EdgeS001G036082P07LogPositive
    q11EdgeS001G036082P07LogDown_exact q11EdgeS001G036082P07LogUp_exact q11EdgeS001G036082P07LogY_exact q11EdgeS001G036082P07LogH0_exact q11EdgeS001G036082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P07LogDown = N3.frac (900227054453) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G036082P07LogUp = N3.frac (450113527227) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G036082P07LogY = N3.frac (-199284573323) (1999738682229) := rfl
  have hBridge7 : q11EdgeS001G036082P07LogH0 = N3.frac (11970800014592977985823897754340894572229754464991112494838854173727885911478372564202271112038150127076525989731519308149164) (11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345) := rfl
  have hBridge8 : q11EdgeS001G036082P07LogP6 = N3.frac (3923595011250610762246528057070121679960967076935356246332450592505236907102796667447939353382358938045386091957153417309903586410469521) (4089582467557562291941904032921448999336655826472574411335846493832058339276542741289554728196444058995773026710538199221142814020108079857347434641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (900227054453 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 900227054452 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G036082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1999738682229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1999738682228 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-199284573323 : Int) * 1 < (0 : Int) * 1999738682229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199284573322 rfl
  have hBridge16 : q11EdgeS001G036082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G036082P07LogY) = N3.frac (199284573323) (1999738682229) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-199284573323) (1999738682229))
  have hInt18 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23859015119743786741882350882846925216446375050724660089513766746353659176076625677696051029381173749392120086524460278338456470964917005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-199284573323 : Int) * (11970800014592977985823897754340894572229754464991112494838854173727885911478372564202271112038150127076525989731519308149164 : Int) * (23859015119743786741882350882846925216446375050724660089513766746353659176076625677696051029381173749392120086524460278338456470964917005 : Int) = (-2385595773243123791416847406590603045916933223280807994521055093653579460175790424599479022430091476972663711232766104649042304579151972 : Int) * 1999738682229 * 11931066459718346600751932402373128018685257764317095938180762648522025504112882803781359702334968573437542917523692203212345 := rfl
  have hBridge22 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogH0) = N3.frac (-2385595773243123791416847406590603045916933223280807994521055093653579460175790424599479022430091476972663711232766104649042304579151972) (23859015119743786741882350882846925216446375050724660089513766746353659176076625677696051029381173749392120086524460278338456470964917005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (23859015119743786741882350882846925216446375050724660089513766746353659176076625677696051029381173749392120086524460278338456470964917005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23859015119743786741882350882846925216446375050724660089513766746353659176076625677696051029381173749392120086524460278338456470964917005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2385595773243123791416847406590603045916933223280807994521055093653579460175790424599479022430091476972663711232766104649042304579151972 : Int) * (23859015119743786741882350882846925216446375050724660089513766746353659176076625677696051029381173749392120086524460278338456470964917005 : Int) = (-4771191546486247582833694813181206091833866446561615989042110187307158920351580849198958044860182953945327422465532209298084609158303944 : Int) * 1 * 23859015119743786741882350882846925216446375050724660089513766746353659176076625677696051029381173749392120086524460278338456470964917005 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogH0)) = N3.frac (-4771191546486247582833694813181206091833866446561615989042110187307158920351580849198958044860182953945327422465532209298084609158303944) (23859015119743786741882350882846925216446375050724660089513766746353659176076625677696051029381173749392120086524460278338456470964917005) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4089582467557562291941904032921448999336655826472574411335846493832058339276542741289554728196444058995773026710538199221142814020108079857347434641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8178096254540381761891484156219519055002714817565980846733891067125950319819523774677369440285733312379923085515314477137854805063983757522087457252407045694789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (199284573323 : Int) * (3923595011250610762246528057070121679960967076935356246332450592505236907102796667447939353382358938045386091957153417309903586410469521 : Int) * (8178096254540381761891484156219519055002714817565980846733891067125950319819523774677369440285733312379923085515314477137854805063983757522087457252407045694789 : Int) = (781911957709329350377451140791367392482713283221512984003365299936384678675013021972388917354383917843610158944479760766255498680077879632581188283 : Int) * 1999738682229 * 4089582467557562291941904032921448999336655826472574411335846493832058339276542741289554728196444058995773026710538199221142814020108079857347434641 := rfl
  have hBridge32 : ((-q11EdgeS001G036082P07LogY) * q11EdgeS001G036082P07LogP6) = N3.frac (781911957709329350377451140791367392482713283221512984003365299936384678675013021972388917354383917843610158944479760766255498680077879632581188283) (8178096254540381761891484156219519055002714817565980846733891067125950319819523774677369440285733312379923085515314477137854805063983757522087457252407045694789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1999738682229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-199284573323 : Int) * (-199284573323 : Int) * (3998954797202977440408441 : Int) = (39714341164530163262329 : Int) * 1999738682229 * 1999738682229 := rfl
  have hBridge37 : (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) = N3.frac (39714341164530163262329) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G036082P07LogY ^ 2) = (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogY) := pow_two q11EdgeS001G036082P07LogY
  have hBridge39 : (q11EdgeS001G036082P07LogY ^ 2) = N3.frac (39714341164530163262329) (3998954797202977440408441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3998954797202977440408441 - (39714341164530163262329 : Int) * 1) * (3998954797202977440408441 : Int) = (3959240456038447277146112 : Int) * 1 * 3998954797202977440408441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G036082P07LogY ^ 2)) = N3.frac (3959240456038447277146112) (3998954797202977440408441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8178096254540381761891484156219519055002714817565980846733891067125950319819523774677369440285733312379923085515314477137854805063983757522087457252407045694789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3998954797202977440408441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8096878105999079913414779928242138158833854484854370430088399955404122286911516037164462093470599012580922781820926832772944742467285123322163438850760400437248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3959240456038447277146112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (781911957709329350377451140791367392482713283221512984003365299936384678675013021972388917354383917843610158944479760766255498680077879632581188283 : Int) * 3998954797202977440408441 * (8096878105999079913414779928242138158833854484854370430088399955404122286911516037164462093470599012580922781820926832772944742467285123322163438850760400437248 : Int) = (781911957709329350377451140791367392482713283221512984003365299936384678675013021972388917354383917843610158944479760766255498680077879632581188283 : Int) * 8178096254540381761891484156219519055002714817565980846733891067125950319819523774677369440285733312379923085515314477137854805063983757522087457252407045694789 * (3959240456038447277146112 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G036082P07LogY) * q11EdgeS001G036082P07LogP6) / ((1 : Rat) - (q11EdgeS001G036082P07LogY ^ 2))) = N3.frac (781911957709329350377451140791367392482713283221512984003365299936384678675013021972388917354383917843610158944479760766255498680077879632581188283) (8096878105999079913414779928242138158833854484854370430088399955404122286911516037164462093470599012580922781820926832772944742467285123322163438850760400437248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8096878105999079913414779928242138158833854484854370430088399955404122286911516037164462093470599012580922781820926832772944742467285123322163438850760400437248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4048439052999539956707389964121069079416927242427185215044199977702061143455758018582231046735299506290461390910463416386472371233642561661081719425380200218624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (781911957709329350377451140791367392482713283221512984003365299936384678675013021972388917354383917843610158944479760766255498680077879632581188283 : Int) * (4048439052999539956707389964121069079416927242427185215044199977702061143455758018582231046735299506290461390910463416386472371233642561661081719425380200218624 : Int) = (781911957709329350377451140791367392482713283221512984003365299936384678675013021972388917354383917843610158944479760766255498680077879632581188283 : Int) * 1 * 8096878105999079913414779928242138158833854484854370430088399955404122286911516037164462093470599012580922781820926832772944742467285123322163438850760400437248 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G036082P07LogY) * q11EdgeS001G036082P07LogP6) / ((1 : Rat) - (q11EdgeS001G036082P07LogY ^ 2)))) = N3.frac (781911957709329350377451140791367392482713283221512984003365299936384678675013021972388917354383917843610158944479760766255498680077879632581188283) (4048439052999539956707389964121069079416927242427185215044199977702061143455758018582231046735299506290461390910463416386472371233642561661081719425380200218624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G036082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G036082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G036082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G036082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((450113527227 : Int) * 1099511627776 - (900227054453 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G036082P07LogUp - q11EdgeS001G036082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900227054453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (900227054453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (900227054453 : Int) = (1 : Int) * 1099511627776 * (900227054453 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G036082P07LogUp - q11EdgeS001G036082P07LogDown) / q11EdgeS001G036082P07LogDown) = N3.frac (1) (900227054453) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (23859015119743786741882350882846925216446375050724660089513766746353659176076625677696051029381173749392120086524460278338456470964917005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4048439052999539956707389964121069079416927242427185215044199977702061143455758018582231046735299506290461390910463416386472371233642561661081719425380200218624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4771191546486247582833694813181206091833866446561615989042110187307158920351580849198958044860182953945327422465532209298084609158303944 : Int) * 4048439052999539956707389964121069079416927242427185215044199977702061143455758018582231046735299506290461390910463416386472371233642561661081719425380200218624 - (781911957709329350377451140791367392482713283221512984003365299936384678675013021972388917354383917843610158944479760766255498680077879632581188283 : Int) * 23859015119743786741882350882846925216446375050724660089513766746353659176076625677696051029381173749392120086524460278338456470964917005) * (141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840 : Int) = (-28335441891562860020458305178841779790779397605453997874353701028841992444953925966481052937855869057990705209139571885550242743694460482651602102284888232388497 : Int) * 23859015119743786741882350882846925216446375050724660089513766746353659176076625677696051029381173749392120086524460278338456470964917005 * 4048439052999539956707389964121069079416927242427185215044199977702061143455758018582231046735299506290461390910463416386472371233642561661081719425380200218624 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P07LogY) * q11EdgeS001G036082P07LogP6) / ((1 : Rat) - (q11EdgeS001G036082P07LogY ^ 2))))) = N3.frac (-28335441891562860020458305178841779790779397605453997874353701028841992444953925966481052937855869057990705209139571885550242743694460482651602102284888232388497) (141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G036082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13513123212335958336330284952567807939490552280898235561995220109898771288008835854566391624043987533585181110560056645729687976186512914480005281437712384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-28335441891562860020458305178841779790779397605453997874353701028841992444953925966481052937855869057990705209139571885550242743694460482651602102284888232388497 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840) * (13513123212335958336330284952567807939490552280898235561995220109898771288008835854566391624043987533585181110560056645729687976186512914480005281437712384000000000000000000000 : Int) = (6664304937589297694800158537334253942802983519670895400097938962385832368062014378251708740261610506507351619936562185136535956554589463433251221586638083973832670756444829503 : Int) * 141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P07LogY) * q11EdgeS001G036082P07LogP6) / ((1 : Rat) - (q11EdgeS001G036082P07LogY ^ 2))))) + ((q11EdgeS001G036082P07LogK : Rat) * L2.lo)) = N3.frac (6664304937589297694800158537334253942802983519670895400097938962385832368062014378251708740261610506507351619936562185136535956554589463433251221586638083973832670756444829503) (13513123212335958336330284952567807939490552280898235561995220109898771288008835854566391624043987533585181110560056645729687976186512914480005281437712384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (23859015119743786741882350882846925216446375050724660089513766746353659176076625677696051029381173749392120086524460278338456470964917005 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4048439052999539956707389964121069079416927242427185215044199977702061143455758018582231046735299506290461390910463416386472371233642561661081719425380200218624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4771191546486247582833694813181206091833866446561615989042110187307158920351580849198958044860182953945327422465532209298084609158303944 : Int) * 4048439052999539956707389964121069079416927242427185215044199977702061143455758018582231046735299506290461390910463416386472371233642561661081719425380200218624 + (781911957709329350377451140791367392482713283221512984003365299936384678675013021972388917354383917843610158944479760766255498680077879632581188283 : Int) * 23859015119743786741882350882846925216446375050724660089513766746353659176076625677696051029381173749392120086524460278338456470964917005) * (141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840 : Int) = (-28335441891508126183418652124315358210924001887980207944528195119961756873958379038973802026317801833775898334890519174424129160440822597743996650710607549208687 : Int) * 23859015119743786741882350882846925216446375050724660089513766746353659176076625677696051029381173749392120086524460278338456470964917005 * 4048439052999539956707389964121069079416927242427185215044199977702061143455758018582231046735299506290461390910463416386472371233642561661081719425380200218624 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P07LogY) * q11EdgeS001G036082P07LogP6) / ((1 : Rat) - (q11EdgeS001G036082P07LogY ^ 2))))) = N3.frac (-28335441891508126183418652124315358210924001887980207944528195119961756873958379038973802026317801833775898334890519174424129160440822597743996650710607549208687) (141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900227054453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-28335441891508126183418652124315358210924001887980207944528195119961756873958379038973802026317801833775898334890519174424129160440822597743996650710607549208687 : Int) * 900227054453 + (1 : Int) * 141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840) * (141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840 : Int) = (-28335441891350726596110002005215582583883094207449578974778773926461323372696512092294230448140667688547806006383537508143076108742367975901696912445269792823407 : Int) * 141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840 * 900227054453 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P07LogY) * q11EdgeS001G036082P07LogP6) / ((1 : Rat) - (q11EdgeS001G036082P07LogY ^ 2))))) + ((q11EdgeS001G036082P07LogUp - q11EdgeS001G036082P07LogDown) / q11EdgeS001G036082P07LogDown)) = N3.frac (-28335441891350726596110002005215582583883094207449578974778773926461323372696512092294230448140667688547806006383537508143076108742367975901696912445269792823407) (141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G036082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (13513123212335958336330284952567807939490552280898235561995220109898771288008835854566391624043987533585181110560056645729687976186512914480005281437712384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-28335441891350726596110002005215582583883094207449578974778773926461323372696512092294230448140667688547806006383537508143076108742367975901696912445269792823407 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840) * (13513123212335958336330284952567807939490552280898235561995220109898771288008835854566391624043987533585181110560056645729687976186512914480005281437712384000000000000000000000 : Int) = (6664304937609528314658900158397599003664672328755659529484318161973236672068968654661467749597715176087170087018754592756711583655911516038253789148054321730869629468058323137 : Int) * 141695366854983898484758648744237417779592453484951482526546999219572140020951530650378086635735482720166148681866219573526532993177489658137860179888307007651840 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P07LogY) * q11EdgeS001G036082P07LogP6) / ((1 : Rat) - (q11EdgeS001G036082P07LogY ^ 2))))) + ((q11EdgeS001G036082P07LogUp - q11EdgeS001G036082P07LogDown) / q11EdgeS001G036082P07LogDown)) + ((q11EdgeS001G036082P07LogK : Rat) * L2.hi)) = N3.frac (6664304937609528314658900158397599003664672328755659529484318161973236672068968654661467749597715176087170087018754592756711583655911516038253789148054321730869629468058323137) (13513123212335958336330284952567807939490552280898235561995220109898771288008835854566391624043987533585181110560056645729687976186512914480005281437712384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13513123212335958336330284952567807939490552280898235561995220109898771288008835854566391624043987533585181110560056645729687976186512914480005281437712384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (542249238372 : Int) * 13513123212335958336330284952567807939490552280898235561995220109898771288008835854566391624043987533585181110560056645729687976186512914480005281437712384000000000000000000000 ≤ (6664304937589297694800158537334253942802983519670895400097938962385832368062014378251708740261610506507351619936562185136535956554589463433251221586638083973832670756444829503 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8275354902545531439622819579527773775932279642562165058432114627121485000061233612357353380774792360368139524819791124947176647587645888527859739470139564868127729582319075328 rfl
  have hInt115 : (6664304937589297694800158537334253942802983519670895400097938962385832368062014378251708740261610506507351619936562185136535956554589463433251221586638083973832670756444829503 : Int) * 1099511627776 < ((542249238372 : Int)+1) * 13513123212335958336330284952567807939490552280898235561995220109898771288008835854566391624043987533585181110560056645729687976186512914480005281437712384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5237768309790426896707465373040034163558272638336070503563105482777286287947602242209038243269195173217041585740265520782511328598867025952145541967572819131872270417680924671 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P07LogY) * q11EdgeS001G036082P07LogP6) / ((1 : Rat) - (q11EdgeS001G036082P07LogY ^ 2))))) + ((q11EdgeS001G036082P07LogK : Rat) * L2.lo))) = N3.frac (542249238372) 1099511627776 := root129_rdn_cert (542249238372 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (13513123212335958336330284952567807939490552280898235561995220109898771288008835854566391624043987533585181110560056645729687976186512914480005281437712384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((542249238375 : Int)-1) * 13513123212335958336330284952567807939490552280898235561995220109898771288008835854566391624043987533585181110560056645729687976186512914480005281437712384000000000000000000000 < (6664304937609528314658900158397599003664672328755659529484318161973236672068968654661467749597715176087170087018754592756711583655911516038253789148054321730869629468058323137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3492910249676085725321745549997409570103079743398963715576568292638598103341927430246196469507649993324224588987487926663991236546494279680031604712252468466783870467872653311 rfl
  have hInt119 : (6664304937609528314658900158397599003664672328755659529484318161973236672068968654661467749597715176087170087018754592756711583655911516038253789148054321730869629468058323137 : Int) * 1099511627776 ≤ (542249238375 : Int) * 13513123212335958336330284952567807939490552280898235561995220109898771288008835854566391624043987533585181110560056645729687976186512914480005281437712384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10020212962659872611008539402570398369387472537499271846418651817260173184666908424320195154536337540260956521572568719065696739640018634799973676725459915533216129532127346688 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P07LogY) * q11EdgeS001G036082P07LogP6) / ((1 : Rat) - (q11EdgeS001G036082P07LogY ^ 2))))) + ((q11EdgeS001G036082P07LogUp - q11EdgeS001G036082P07LogDown) / q11EdgeS001G036082P07LogDown)) + ((q11EdgeS001G036082P07LogK : Rat) * L2.hi))) = N3.frac (542249238375) 1099511627776 := root129_rup_cert (542249238375 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G036082P07LogPositive.lo = N3.frac (135562309593) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G036082P07LogPositive.hi = N3.frac (542249238375) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (542249238372 : Int) * 274877906944 = (135562309593 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G036082P07LogY) * q11EdgeS001G036082P07LogP6) / ((1 : Rat) - (q11EdgeS001G036082P07LogY ^ 2))))) + ((q11EdgeS001G036082P07LogK : Rat) * L2.lo))) = q11EdgeS001G036082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (542249238375 : Int) * 1099511627776 = (542249238375 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G036082P07LogY * q11EdgeS001G036082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G036082P07LogY) * q11EdgeS001G036082P07LogP6) / ((1 : Rat) - (q11EdgeS001G036082P07LogY ^ 2))))) + ((q11EdgeS001G036082P07LogUp - q11EdgeS001G036082P07LogDown) / q11EdgeS001G036082P07LogDown)) + ((q11EdgeS001G036082P07LogK : Rat) * L2.hi))) = q11EdgeS001G036082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G036082P07LogValue : QI := ⟨((135562309593 : Rat) / 274877906944), ((542249238375 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G036082P07LogValue_exact : logI q11EdgeS001G036082P07LogArgument = q11EdgeS001G036082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G036082P07LogArgument q11EdgeS001G036082P07LogK q11EdgeS001G036082P07LogPositive q11EdgeS001G036082P07LogValue q11EdgeS001G036082P07LogK_exact q11EdgeS001G036082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P07LogArgument = N3.frac (9827756030856007986796321893463155449) (6001670343838218251591366877094140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6001670343838218251591366877094140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6001670343838218251591366877094140624 rfl
  have hInt7 : (0 : Int) * 6001670343838218251591366877094140625 < (9827756030856007986796321893463155449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9827756030856007986796321893463155448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G036082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P07LogPositive.lo = N3.frac (135562309593) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G036082P07LogPositive.hi = N3.frac (542249238375) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G036082P07LogValue.lo = N3.frac (135562309593) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G036082P07LogValue.hi = N3.frac (542249238375) (1099511627776) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (135562309593 : Int) * 274877906944 = (135562309593 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G036082P07LogPositive.lo = q11EdgeS001G036082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (542249238375 : Int) * 1099511627776 = (542249238375 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G036082P07LogPositive.hi = q11EdgeS001G036082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G036082P07AtanMagnitude : Rat := ((3117675139994496107 : Rat) / 328417040234375000)
def q11EdgeS001G036082P07AtanReduced : Rat := ((328417040234375000 : Rat) / 3117675139994496107)
def q11EdgeS001G036082P07AtanRatio : Rat := ((328417040234375000 : Rat) / 3117675139994496107)
def q11EdgeS001G036082P07AtanDown : Rat := ((57911478631 : Rat) / 549755813888)
def q11EdgeS001G036082P07AtanUp : Rat := ((115822957263 : Rat) / 1099511627776)
def q11EdgeS001G036082P07AtanIndex : Nat := 0
theorem q11EdgeS001G036082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G036082P07AtanArgument = q11EdgeS001G036082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G036082P07AtanArgument = N3.frac (3117675139994496107) (328417040234375000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (328417040234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328417040234374999 rfl
  have hInt5 : (0 : Int) * 328417040234375000 ≤ (3117675139994496107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3117675139994496107 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G036082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G036082P07AtanMagnitude = N3.frac (3117675139994496107) (328417040234375000) := rfl
  have hInt8 : (328417040234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (328417040234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3117675139994496107 : Int) * 328417040234375000 = (3117675139994496107 : Int) * 328417040234375000 := rfl
  have hBridge11 : q11EdgeS001G036082P07AtanArgument = q11EdgeS001G036082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G036082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G036082P07AtanMagnitude = q11EdgeS001G036082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G036082P07AtanMagnitude = N3.frac (3117675139994496107) (328417040234375000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (328417040234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328417040234374999 rfl
  have hInt5 : (1 : Int) * 328417040234375000 < (3117675139994496107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2789258099760121106 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G036082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (328417040234375000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3117675139994496107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3117675139994496107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 328417040234375000 * (3117675139994496107 : Int) = (328417040234375000 : Int) * 1 * (3117675139994496107 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G036082P07AtanMagnitude) = N3.frac (328417040234375000) (3117675139994496107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G036082P07AtanReduced = N3.frac (328417040234375000) (3117675139994496107) := rfl
  have hInt14 : (3117675139994496107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3117675139994496107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (328417040234375000 : Int) * 3117675139994496107 = (328417040234375000 : Int) * 3117675139994496107 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G036082P07AtanMagnitude) = q11EdgeS001G036082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G036082P07AtanIndex_exact : atIdx q11EdgeS001G036082P07AtanReduced = q11EdgeS001G036082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G036082P07AtanReduced = N3.frac (328417040234375000) (3117675139994496107) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (3117675139994496107 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3117675139994496106 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (328417040234375000 : Int) * 8 < (1 : Int) * 3117675139994496107 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490338818119496106 rfl
  have hBridge13 : q11EdgeS001G036082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G036082P07AtanIndex]
theorem q11EdgeS001G036082P07AtanRatio_exact : (q11EdgeS001G036082P07AtanReduced - (q11EdgeS001G036082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G036082P07AtanReduced * ((q11EdgeS001G036082P07AtanIndex : Rat) / 4)) = q11EdgeS001G036082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G036082P07AtanReduced = N3.frac (328417040234375000) (3117675139994496107) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G036082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G036082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G036082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G036082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (3117675139994496107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3117675139994496107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((328417040234375000 : Int) * 1 - (0 : Int) * 3117675139994496107) * (3117675139994496107 : Int) = (328417040234375000 : Int) * 3117675139994496107 * 1 := rfl
  have hBridge16 : (q11EdgeS001G036082P07AtanReduced - ((q11EdgeS001G036082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (328417040234375000) (3117675139994496107) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (3117675139994496107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (328417040234375000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3117675139994496107 * 1 := rfl
  have hBridge22 : (q11EdgeS001G036082P07AtanReduced * ((q11EdgeS001G036082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G036082P07AtanReduced * ((q11EdgeS001G036082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (3117675139994496107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3117675139994496107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (328417040234375000 : Int) * 1 * (3117675139994496107 : Int) = (328417040234375000 : Int) * 3117675139994496107 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P07AtanReduced - ((q11EdgeS001G036082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P07AtanReduced * ((q11EdgeS001G036082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (328417040234375000) (3117675139994496107) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G036082P07AtanRatio = N3.frac (328417040234375000) (3117675139994496107) := rfl
  have hInt35 : (3117675139994496107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3117675139994496107 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (328417040234375000 : Int) * 3117675139994496107 = (328417040234375000 : Int) * 3117675139994496107 := rfl
  have hBridge38 : ((q11EdgeS001G036082P07AtanReduced - ((q11EdgeS001G036082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G036082P07AtanReduced * ((q11EdgeS001G036082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G036082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G036082P07AtanDown_exact : rdn q11EdgeS001G036082P07AtanRatio = q11EdgeS001G036082P07AtanDown := by
  have hBridge1 : q11EdgeS001G036082P07AtanRatio = N3.frac (328417040234375000) (3117675139994496107) := rfl
  have hInt2 : 0 < (3117675139994496107 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (115822957262 : Int) * 3117675139994496107 ≤ (328417040234375000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1091351283713620966 rfl
  have hInt4 : (328417040234375000 : Int) * 1099511627776 < ((115822957262 : Int)+1) * 3117675139994496107 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2026323856280875140 rfl
  have hBridge5 : (rdn q11EdgeS001G036082P07AtanRatio) = N3.frac (115822957262) 1099511627776 := root129_rdn_cert (115822957262 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115822957262 : Int) * 549755813888 = (57911478631 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G036082P07AtanRatio) = q11EdgeS001G036082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G036082P07AtanUp_exact : rup q11EdgeS001G036082P07AtanRatio = q11EdgeS001G036082P07AtanUp := by
  have hBridge1 : q11EdgeS001G036082P07AtanRatio = N3.frac (328417040234375000) (3117675139994496107) := rfl
  have hInt2 : 0 < (3117675139994496107 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((115822957263 : Int)-1) * 3117675139994496107 < (328417040234375000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1091351283713620965 rfl
  have hInt4 : (328417040234375000 : Int) * 1099511627776 ≤ (115822957263 : Int) * 3117675139994496107 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2026323856280875141 rfl
  have hBridge5 : (rup q11EdgeS001G036082P07AtanRatio) = N3.frac (115822957263) 1099511627776 := root129_rup_cert (115822957263 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G036082P07AtanUp = N3.frac (115822957263) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (115822957263 : Int) * 1099511627776 = (115822957263 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G036082P07AtanRatio) = q11EdgeS001G036082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G036082P07AtanH0 : Rat := ((8705682492714411297334838927928173740496893143428516535462181642025529583364943431839920465313686556081088295754619014837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G036082P07AtanH1 : Rat := ((9573314434475991134476736732914195425066822309741204135337824048851039661302025627749656282488443 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G036082P07AtanH2 : Rat := ((18981297729082903442679278417563116408603814869199748354583978987698149717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G036082P07AtanH3 : Rat := ((8965702352300240119954206526218504384226002458719 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G036082P07AtanH4 : Rat := ((3294362349725171303734535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G036082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G036082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G036082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G036082P07AtanP1 : Rat := ((3353739357228769634161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G036082P07AtanP2 : Rat := ((11247567676225240900596810294468157778173921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G036082P07AtanP3 : Rat := ((37721410388850725547628784731484246581576553585685271497800915281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G036082P07AtanP4 : Rat := ((126507778631266865521782358616829848250180672577734149843817700855550290221845324514241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G036082P07AtanP5 : Rat := ((424274116191264415906423531022929679206404374346456638681907992786598110922075302590235879102488238604586801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G036082P07AtanP6 : Rat := ((1422904801724095445564046592233439594999940333517151000168912417959196039500467379193934977011970280190781974606803556601339308961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G036082P07AtanH6_exact : hsum (-q11EdgeS001G036082P07AtanDown ^ 2) 6 0 = q11EdgeS001G036082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57911478631 : Int) * (57911478631 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3353739357228769634161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07AtanDown ^ 2) = (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) := pow_two q11EdgeS001G036082P07AtanDown
  have hBridge8 : (q11EdgeS001G036082P07AtanDown ^ 2) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P07AtanDown ^ 2)) = N3.frac (-3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G036082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G036082P07AtanH5_exact : hsum (-q11EdgeS001G036082P07AtanDown ^ 2) 5 1 = q11EdgeS001G036082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57911478631 : Int) * (57911478631 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3353739357228769634161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07AtanDown ^ 2) = (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) := pow_two q11EdgeS001G036082P07AtanDown
  have hBridge8 : (q11EdgeS001G036082P07AtanDown ^ 2) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P07AtanDown ^ 2)) = N3.frac (-3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3353739357228769634161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH6)) = q11EdgeS001G036082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P07AtanDown ^ 2) 5 0 q11EdgeS001G036082P07AtanH6 q11EdgeS001G036082P07AtanH5 q11EdgeS001G036082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_269f315cc7a0d881 : q11EdgeS001G036082P07AtanH4 = N3.frac (3294362349725171303734535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P07AtanH4_exact : hsum (-q11EdgeS001G036082P07AtanDown ^ 2) 4 2 = q11EdgeS001G036082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57911478631 : Int) * (57911478631 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3353739357228769634161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07AtanDown ^ 2) = (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) := pow_two q11EdgeS001G036082P07AtanDown
  have hBridge8 : (q11EdgeS001G036082P07AtanDown ^ 2) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P07AtanDown ^ 2)) = N3.frac (-3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P07AtanH4 = N3.frac (3294362349725171303734535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_269f315cc7a0d881
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3353739357228769634161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3353739357228769634161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH5) = N3.frac (-3353739357228769634161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3353739357228769634161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3294362349725171303734535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH5)) = N3.frac (3294362349725171303734535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3294362349725171303734535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3294362349725171303734535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH5)) = q11EdgeS001G036082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P07AtanDown ^ 2) 4 1 q11EdgeS001G036082P07AtanH5 q11EdgeS001G036082P07AtanH4 q11EdgeS001G036082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c484e7ca799aaf3a : q11EdgeS001G036082P07AtanH3 = N3.frac (8965702352300240119954206526218504384226002458719) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P07AtanH3_exact : hsum (-q11EdgeS001G036082P07AtanDown ^ 2) 3 3 = q11EdgeS001G036082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57911478631 : Int) * (57911478631 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3353739357228769634161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07AtanDown ^ 2) = (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) := pow_two q11EdgeS001G036082P07AtanDown
  have hBridge8 : (q11EdgeS001G036082P07AtanDown ^ 2) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P07AtanDown ^ 2)) = N3.frac (-3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P07AtanH3 = N3.frac (8965702352300240119954206526218504384226002458719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c484e7ca799aaf3a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P07AtanH4 = N3.frac (3294362349725171303734535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_269f315cc7a0d881
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3353739357228769634161 : Int) * (3294362349725171303734535 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-11048432669245955204441910887642399985011450135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH4) = N3.frac (-11048432669245955204441910887642399985011450135) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-11048432669245955204441910887642399985011450135 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8965702352300240119954206526218504384226002458719 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH4)) = N3.frac (8965702352300240119954206526218504384226002458719) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8965702352300240119954206526218504384226002458719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8965702352300240119954206526218504384226002458719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH4)) = q11EdgeS001G036082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P07AtanDown ^ 2) 3 2 q11EdgeS001G036082P07AtanH4 q11EdgeS001G036082P07AtanH3 q11EdgeS001G036082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_d73b7e2a7192bf04 : q11EdgeS001G036082P07AtanH2 = N3.frac (18981297729082903442679278417563116408603814869199748354583978987698149717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P07AtanH2_exact : hsum (-q11EdgeS001G036082P07AtanDown ^ 2) 2 4 = q11EdgeS001G036082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57911478631 : Int) * (57911478631 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3353739357228769634161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07AtanDown ^ 2) = (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) := pow_two q11EdgeS001G036082P07AtanDown
  have hBridge8 : (q11EdgeS001G036082P07AtanDown ^ 2) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P07AtanDown ^ 2)) = N3.frac (-3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P07AtanH2 = N3.frac (18981297729082903442679278417563116408603814869199748354583978987698149717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d73b7e2a7192bf04
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P07AtanH3 = N3.frac (8965702352300240119954206526218504384226002458719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c484e7ca799aaf3a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3353739357228769634161 : Int) * (8965702352300240119954206526218504384226002458719 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-30068628844107875217972966533759629118131840331312635265307632134699759 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH3) = N3.frac (-30068628844107875217972966533759629118131840331312635265307632134699759) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-30068628844107875217972966533759629118131840331312635265307632134699759 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18981297729082903442679278417563116408603814869199748354583978987698149717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH3)) = N3.frac (18981297729082903442679278417563116408603814869199748354583978987698149717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18981297729082903442679278417563116408603814869199748354583978987698149717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18981297729082903442679278417563116408603814869199748354583978987698149717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH3)) = q11EdgeS001G036082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P07AtanDown ^ 2) 2 3 q11EdgeS001G036082P07AtanH3 q11EdgeS001G036082P07AtanH2 q11EdgeS001G036082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d505f123fb4e0efc : q11EdgeS001G036082P07AtanH1 = N3.frac (9573314434475991134476736732914195425066822309741204135337824048851039661302025627749656282488443) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P07AtanH1_exact : hsum (-q11EdgeS001G036082P07AtanDown ^ 2) 1 5 = q11EdgeS001G036082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57911478631 : Int) * (57911478631 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3353739357228769634161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07AtanDown ^ 2) = (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) := pow_two q11EdgeS001G036082P07AtanDown
  have hBridge8 : (q11EdgeS001G036082P07AtanDown ^ 2) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P07AtanDown ^ 2)) = N3.frac (-3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P07AtanH1 = N3.frac (9573314434475991134476736732914195425066822309741204135337824048851039661302025627749656282488443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d505f123fb4e0efc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P07AtanH2 = N3.frac (18981297729082903442679278417563116408603814869199748354583978987698149717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_d73b7e2a7192bf04
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3353739357228769634161 : Int) * (18981297729082903442679278417563116408603814869199748354583978987698149717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-63658325245302401328927605467963529488348484485100354071680080190615742122348728799254695682437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH2) = N3.frac (-63658325245302401328927605467963529488348484485100354071680080190615742122348728799254695682437) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-63658325245302401328927605467963529488348484485100354071680080190615742122348728799254695682437 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9573314434475991134476736732914195425066822309741204135337824048851039661302025627749656282488443 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH2)) = N3.frac (9573314434475991134476736732914195425066822309741204135337824048851039661302025627749656282488443) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9573314434475991134476736732914195425066822309741204135337824048851039661302025627749656282488443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9573314434475991134476736732914195425066822309741204135337824048851039661302025627749656282488443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH2)) = q11EdgeS001G036082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P07AtanDown ^ 2) 1 4 q11EdgeS001G036082P07AtanH2 q11EdgeS001G036082P07AtanH1 q11EdgeS001G036082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_fe45c9f34bff9945 : q11EdgeS001G036082P07AtanH0 = N3.frac (8705682492714411297334838927928173740496893143428516535462181642025529583364943431839920465313686556081088295754619014837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P07AtanH0_exact : hsum (-q11EdgeS001G036082P07AtanDown ^ 2) 0 6 = q11EdgeS001G036082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (57911478631 : Int) * (57911478631 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3353739357228769634161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G036082P07AtanDown ^ 2) = (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) := pow_two q11EdgeS001G036082P07AtanDown
  have hBridge8 : (q11EdgeS001G036082P07AtanDown ^ 2) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G036082P07AtanDown ^ 2)) = N3.frac (-3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G036082P07AtanH0 = N3.frac (8705682492714411297334838927928173740496893143428516535462181642025529583364943431839920465313686556081088295754619014837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fe45c9f34bff9945
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G036082P07AtanH1 = N3.frac (9573314434475991134476736732914195425066822309741204135337824048851039661302025627749656282488443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d505f123fb4e0efc
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3353739357228769634161 : Int) * (9573314434475991134476736732914195425066822309741204135337824048851039661302025627749656282488443 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-32106401398028412780161004679674056917589837189900917622031903300001676682277993347307219369592336424189527375820501323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH1) = N3.frac (-32106401398028412780161004679674056917589837189900917622031903300001676682277993347307219369592336424189527375820501323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-32106401398028412780161004679674056917589837189900917622031903300001676682277993347307219369592336424189527375820501323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8705682492714411297334838927928173740496893143428516535462181642025529583364943431839920465313686556081088295754619014837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH1)) = N3.frac (8705682492714411297334838927928173740496893143428516535462181642025529583364943431839920465313686556081088295754619014837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8705682492714411297334838927928173740496893143428516535462181642025529583364943431839920465313686556081088295754619014837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8705682492714411297334838927928173740496893143428516535462181642025529583364943431839920465313686556081088295754619014837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G036082P07AtanDown ^ 2)) * q11EdgeS001G036082P07AtanH1)) = q11EdgeS001G036082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G036082P07AtanDown ^ 2) 0 5 q11EdgeS001G036082P07AtanH1 q11EdgeS001G036082P07AtanH0 q11EdgeS001G036082P07AtanH1_exact hBridge33
theorem q11EdgeS001G036082P07AtanP0_exact : (q11EdgeS001G036082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G036082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G036082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G036082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f614b7f69fecab9b : q11EdgeS001G036082P07AtanP1 = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P07AtanP1_exact : (q11EdgeS001G036082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G036082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G036082P07AtanP1 = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f614b7f69fecab9b
  have hBridge2 : q11EdgeS001G036082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57911478631 : Int) * (57911478631 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3353739357228769634161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P07AtanDown ^ 2) = (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) := pow_two q11EdgeS001G036082P07AtanDown
  have hBridge10 : (q11EdgeS001G036082P07AtanDown ^ 2) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3353739357228769634161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3353739357228769634161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P07AtanP0 * (q11EdgeS001G036082P07AtanDown ^ 2)) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3353739357228769634161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3353739357228769634161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P07AtanP0 * (q11EdgeS001G036082P07AtanDown ^ 2)) = q11EdgeS001G036082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P07AtanDown ^ 2) 0 q11EdgeS001G036082P07AtanP0 q11EdgeS001G036082P07AtanP1 q11EdgeS001G036082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_94e903fa2f65f475 : q11EdgeS001G036082P07AtanP2 = N3.frac (11247567676225240900596810294468157778173921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P07AtanP2_exact : (q11EdgeS001G036082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G036082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G036082P07AtanP2 = N3.frac (11247567676225240900596810294468157778173921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_94e903fa2f65f475
  have hBridge2 : q11EdgeS001G036082P07AtanP1 = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f614b7f69fecab9b
  have hBridge3 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57911478631 : Int) * (57911478631 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3353739357228769634161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P07AtanDown ^ 2) = (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) := pow_two q11EdgeS001G036082P07AtanDown
  have hBridge10 : (q11EdgeS001G036082P07AtanDown ^ 2) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3353739357228769634161 : Int) * (3353739357228769634161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (11247567676225240900596810294468157778173921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P07AtanP1 * (q11EdgeS001G036082P07AtanDown ^ 2)) = N3.frac (11247567676225240900596810294468157778173921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11247567676225240900596810294468157778173921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (11247567676225240900596810294468157778173921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P07AtanP1 * (q11EdgeS001G036082P07AtanDown ^ 2)) = q11EdgeS001G036082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P07AtanDown ^ 2) 1 q11EdgeS001G036082P07AtanP1 q11EdgeS001G036082P07AtanP2 q11EdgeS001G036082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7b2522c5dc4d3bd1 : q11EdgeS001G036082P07AtanP3 = N3.frac (37721410388850725547628784731484246581576553585685271497800915281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P07AtanP3_exact : (q11EdgeS001G036082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G036082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G036082P07AtanP3 = N3.frac (37721410388850725547628784731484246581576553585685271497800915281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7b2522c5dc4d3bd1
  have hBridge2 : q11EdgeS001G036082P07AtanP2 = N3.frac (11247567676225240900596810294468157778173921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_94e903fa2f65f475
  have hBridge3 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57911478631 : Int) * (57911478631 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3353739357228769634161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P07AtanDown ^ 2) = (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) := pow_two q11EdgeS001G036082P07AtanDown
  have hBridge10 : (q11EdgeS001G036082P07AtanDown ^ 2) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11247567676225240900596810294468157778173921 : Int) * (3353739357228769634161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (37721410388850725547628784731484246581576553585685271497800915281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P07AtanP2 * (q11EdgeS001G036082P07AtanDown ^ 2)) = N3.frac (37721410388850725547628784731484246581576553585685271497800915281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37721410388850725547628784731484246581576553585685271497800915281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (37721410388850725547628784731484246581576553585685271497800915281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P07AtanP2 * (q11EdgeS001G036082P07AtanDown ^ 2)) = q11EdgeS001G036082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P07AtanDown ^ 2) 2 q11EdgeS001G036082P07AtanP2 q11EdgeS001G036082P07AtanP3 q11EdgeS001G036082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fff3644d897ece6b : q11EdgeS001G036082P07AtanP4 = N3.frac (126507778631266865521782358616829848250180672577734149843817700855550290221845324514241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P07AtanP4_exact : (q11EdgeS001G036082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G036082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G036082P07AtanP4 = N3.frac (126507778631266865521782358616829848250180672577734149843817700855550290221845324514241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fff3644d897ece6b
  have hBridge2 : q11EdgeS001G036082P07AtanP3 = N3.frac (37721410388850725547628784731484246581576553585685271497800915281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_7b2522c5dc4d3bd1
  have hBridge3 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57911478631 : Int) * (57911478631 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3353739357228769634161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P07AtanDown ^ 2) = (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) := pow_two q11EdgeS001G036082P07AtanDown
  have hBridge10 : (q11EdgeS001G036082P07AtanDown ^ 2) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37721410388850725547628784731484246581576553585685271497800915281 : Int) * (3353739357228769634161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (126507778631266865521782358616829848250180672577734149843817700855550290221845324514241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P07AtanP3 * (q11EdgeS001G036082P07AtanDown ^ 2)) = N3.frac (126507778631266865521782358616829848250180672577734149843817700855550290221845324514241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126507778631266865521782358616829848250180672577734149843817700855550290221845324514241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (126507778631266865521782358616829848250180672577734149843817700855550290221845324514241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P07AtanP3 * (q11EdgeS001G036082P07AtanDown ^ 2)) = q11EdgeS001G036082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P07AtanDown ^ 2) 3 q11EdgeS001G036082P07AtanP3 q11EdgeS001G036082P07AtanP4 q11EdgeS001G036082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_71a1adcd6c5658d6 : q11EdgeS001G036082P07AtanP5 = N3.frac (424274116191264415906423531022929679206404374346456638681907992786598110922075302590235879102488238604586801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P07AtanP5_exact : (q11EdgeS001G036082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G036082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G036082P07AtanP5 = N3.frac (424274116191264415906423531022929679206404374346456638681907992786598110922075302590235879102488238604586801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_71a1adcd6c5658d6
  have hBridge2 : q11EdgeS001G036082P07AtanP4 = N3.frac (126507778631266865521782358616829848250180672577734149843817700855550290221845324514241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fff3644d897ece6b
  have hBridge3 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57911478631 : Int) * (57911478631 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3353739357228769634161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P07AtanDown ^ 2) = (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) := pow_two q11EdgeS001G036082P07AtanDown
  have hBridge10 : (q11EdgeS001G036082P07AtanDown ^ 2) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (126507778631266865521782358616829848250180672577734149843817700855550290221845324514241 : Int) * (3353739357228769634161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (424274116191264415906423531022929679206404374346456638681907992786598110922075302590235879102488238604586801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P07AtanP4 * (q11EdgeS001G036082P07AtanDown ^ 2)) = N3.frac (424274116191264415906423531022929679206404374346456638681907992786598110922075302590235879102488238604586801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (424274116191264415906423531022929679206404374346456638681907992786598110922075302590235879102488238604586801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (424274116191264415906423531022929679206404374346456638681907992786598110922075302590235879102488238604586801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P07AtanP4 * (q11EdgeS001G036082P07AtanDown ^ 2)) = q11EdgeS001G036082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P07AtanDown ^ 2) 4 q11EdgeS001G036082P07AtanP4 q11EdgeS001G036082P07AtanP5 q11EdgeS001G036082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7ffb6d0c56c0de5c : q11EdgeS001G036082P07AtanP6 = N3.frac (1422904801724095445564046592233439594999940333517151000168912417959196039500467379193934977011970280190781974606803556601339308961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P07AtanP6_exact : (q11EdgeS001G036082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G036082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G036082P07AtanP6 = N3.frac (1422904801724095445564046592233439594999940333517151000168912417959196039500467379193934977011970280190781974606803556601339308961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7ffb6d0c56c0de5c
  have hBridge2 : q11EdgeS001G036082P07AtanP5 = N3.frac (424274116191264415906423531022929679206404374346456638681907992786598110922075302590235879102488238604586801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_71a1adcd6c5658d6
  have hBridge3 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (57911478631 : Int) * (57911478631 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3353739357228769634161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G036082P07AtanDown ^ 2) = (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanDown) := pow_two q11EdgeS001G036082P07AtanDown
  have hBridge10 : (q11EdgeS001G036082P07AtanDown ^ 2) = N3.frac (3353739357228769634161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (424274116191264415906423531022929679206404374346456638681907992786598110922075302590235879102488238604586801 : Int) * (3353739357228769634161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1422904801724095445564046592233439594999940333517151000168912417959196039500467379193934977011970280190781974606803556601339308961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G036082P07AtanP5 * (q11EdgeS001G036082P07AtanDown ^ 2)) = N3.frac (1422904801724095445564046592233439594999940333517151000168912417959196039500467379193934977011970280190781974606803556601339308961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1422904801724095445564046592233439594999940333517151000168912417959196039500467379193934977011970280190781974606803556601339308961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1422904801724095445564046592233439594999940333517151000168912417959196039500467379193934977011970280190781974606803556601339308961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G036082P07AtanP5 * (q11EdgeS001G036082P07AtanDown ^ 2)) = q11EdgeS001G036082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G036082P07AtanDown ^ 2) 5 q11EdgeS001G036082P07AtanP5 q11EdgeS001G036082P07AtanP6 q11EdgeS001G036082P07AtanP5_exact hBridge19
def q11EdgeS001G036082P07AtanSeries : QI := ⟨((1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769 : Rat) / (45045 * 2 ^ 507)), ((1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G036082P07AtanShifted : QI := ⟨((1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769 : Rat) / (45045 * 2 ^ 507)), ((1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G036082P07AtanPositive : QI := ⟨((527681587620292999435100521123882541419265948199768206204925202404426164218634111524214749849125430077465436737875746708305323004653462533572223528101470572369779534476221 : Rat) / (859165191650390625 * 2 ^ 507)), ((527681587620631295844530749895916531894532033125521529122724235778550143557937827943146937455765156295465865185272953234812578009302669964390341590320538569525079626337347 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G036082P07AtanValue : QI := ⟨((1611711452367 : Rat) / 1099511627776), ((1611711452369 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f9dab542e6743e5c : q11EdgeS001G036082P07AtanSeries.lo = N3.frac (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65a42f7c04ff87da : q11EdgeS001G036082P07AtanSeries.hi = N3.frac (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P07AtanSeries_exact : atser q11EdgeS001G036082P07AtanRatio = q11EdgeS001G036082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G036082P07AtanRatio q11EdgeS001G036082P07AtanDown q11EdgeS001G036082P07AtanUp q11EdgeS001G036082P07AtanH0 q11EdgeS001G036082P07AtanP6 q11EdgeS001G036082P07AtanSeries
    q11EdgeS001G036082P07AtanDown_exact q11EdgeS001G036082P07AtanUp_exact q11EdgeS001G036082P07AtanH0_exact q11EdgeS001G036082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P07AtanDown = N3.frac (57911478631) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G036082P07AtanUp = N3.frac (115822957263) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G036082P07AtanH0 = N3.frac (8705682492714411297334838927928173740496893143428516535462181642025529583364943431839920465313686556081088295754619014837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_fe45c9f34bff9945
  have hBridge7 : q11EdgeS001G036082P07AtanP6 = N3.frac (1422904801724095445564046592233439594999940333517151000168912417959196039500467379193934977011970280190781974606803556601339308961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7ffb6d0c56c0de5c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (57911478631 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 57911478631 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G036082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (57911478631 : Int) * (8705682492714411297334838927928173740496893143428516535462181642025529583364943431839920465313686556081088295754619014837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (504158945645101443031351511826539382675641166597550953419448285870801948023497254627521359039753135704321927942817827097279197448147 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanH0) = N3.frac (504158945645101443031351511826539382675641166597550953419448285870801948023497254627521359039753135704321927942817827097279197448147) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (57911478631 : Int) * (1422904801724095445564046592233439594999940333517151000168912417959196039500467379193934977011970280190781974606803556601339308961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (82402521018992245353586707968015207669468339070753503218282248883154522071471148544702139426032193112475552925621888795333260376875258312391 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanP6) = N3.frac (82402521018992245353586707968015207669468339070753503218282248883154522071471148544702139426032193112475552925621888795333260376875258312391) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (82402521018992245353586707968015207669468339070753503218282248883154522071471148544702139426032193112475552925621888795333260376875258312391 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (82402521018992245353586707968015207669468339070753503218282248883154522071471148544702139426032193112475552925621888795333260376875258312391 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanP6) / (13 : Rat)) = N3.frac (82402521018992245353586707968015207669468339070753503218282248883154522071471148544702139426032193112475552925621888795333260376875258312391) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((504158945645101443031351511826539382675641166597550953419448285870801948023497254627521359039753135704321927942817827097279197448147 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (82402521018992245353586707968015207669468339070753503218282248883154522071471148544702139426032193112475552925621888795333260376875258312391 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanH0) - ((q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanP6) / (13 : Rat))) = N3.frac (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((504158945645101443031351511826539382675641166597550953419448285870801948023497254627521359039753135704321927942817827097279197448147 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (82402521018992245353586707968015207669468339070753503218282248883154522071471148544702139426032193112475552925621888795333260376875258312391 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1980844991385453036356695602941898008106087532022575754056060417348769192973823492703878575624241451153266804587527831635197747583057522361586754947644566399 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanH0) + ((q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanP6) / (13 : Rat))) = N3.frac (1980844991385453036356695602941898008106087532022575754056060417348769192973823492703878575624241451153266804587527831635197747583057522361586754947644566399) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((115822957263 : Int) * 549755813888 - (57911478631 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G036082P07AtanUp - q11EdgeS001G036082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1980844991385453036356695602941898008106087532022575754056060417348769192973823492703878575624241451153266804587527831635197747583057522361586754947644566399 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanH0) + ((q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P07AtanUp - q11EdgeS001G036082P07AtanDown)) = N3.frac (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G036082P07AtanSeries.lo = N3.frac (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9dab542e6743e5c
  have hBridge52 : q11EdgeS001G036082P07AtanSeries.hi = N3.frac (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65a42f7c04ff87da
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanH0) - ((q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanP6) / (13 : Rat))) = q11EdgeS001G036082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanH0) + ((q11EdgeS001G036082P07AtanDown * q11EdgeS001G036082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G036082P07AtanUp - q11EdgeS001G036082P07AtanDown)) = q11EdgeS001G036082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_392b1c0b600a3992 : q11EdgeS001G036082P07AtanShifted.lo = N3.frac (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2515d9dd674a8ff0 : q11EdgeS001G036082P07AtanShifted.hi = N3.frac (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P07AtanShifted_exact : atanS q11EdgeS001G036082P07AtanReduced = q11EdgeS001G036082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G036082P07AtanReduced q11EdgeS001G036082P07AtanRatio q11EdgeS001G036082P07AtanIndex q11EdgeS001G036082P07AtanSeries q11EdgeS001G036082P07AtanShifted
    q11EdgeS001G036082P07AtanIndex_exact q11EdgeS001G036082P07AtanRatio_exact q11EdgeS001G036082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P07AtanSeries.lo = N3.frac (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f9dab542e6743e5c
  have hBridge5 : q11EdgeS001G036082P07AtanSeries.hi = N3.frac (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_65a42f7c04ff87da
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G036082P07AtanSeries.lo) = N3.frac (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G036082P07AtanSeries.hi) = N3.frac (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G036082P07AtanShifted.lo = N3.frac (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_392b1c0b600a3992
  have hBridge17 : q11EdgeS001G036082P07AtanShifted.hi = N3.frac (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2515d9dd674a8ff0
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G036082P07AtanSeries.lo) = q11EdgeS001G036082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G036082P07AtanSeries.hi) = q11EdgeS001G036082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G036082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c0dcc26e199447de : q11EdgeS001G036082P07AtanPositive.lo = N3.frac (527681587620292999435100521123882541419265948199768206204925202404426164218634111524214749849125430077465436737875746708305323004653462533572223528101470572369779534476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_586ff6978bc626e0 : q11EdgeS001G036082P07AtanPositive.hi = N3.frac (527681587620631295844530749895916531894532033125521529122724235778550143557937827943146937455765156295465865185272953234812578009302669964390341590320538569525079626337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G036082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G036082P07AtanPositive_exact : atanP q11EdgeS001G036082P07AtanMagnitude = q11EdgeS001G036082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G036082P07AtanMagnitude q11EdgeS001G036082P07AtanReduced q11EdgeS001G036082P07AtanShifted q11EdgeS001G036082P07AtanPositive
    q11EdgeS001G036082P07AtanReduced_exact q11EdgeS001G036082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P07AtanMagnitude = N3.frac (3117675139994496107) (328417040234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (328417040234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328417040234374999 rfl
  have hInt7 : (1 : Int) * 328417040234375000 < (3117675139994496107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2789258099760121106 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G036082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G036082P07AtanShifted.lo = N3.frac (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_392b1c0b600a3992
  have hBridge24 : q11EdgeS001G036082P07AtanShifted.hi = N3.frac (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2515d9dd674a8ff0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1980844991402618461582401641767897037307263456856858664619578926319771478770494009058265336166028461457526447634512011824695277042081625640941435222500748159 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (527681587620292999435100521123882541419265948199768206204925202404426164218634111524214749849125430077465436737875746708305323004653462533572223528101470572369779534476221 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P07AtanShifted.hi) = N3.frac (527681587620292999435100521123882541419265948199768206204925202404426164218634111524214749849125430077465436737875746708305323004653462533572223528101470572369779534476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1980844991384881986886033986681597652219869186633426338466300095571466496989063231865923280564826665327044401489258376053423187893705862867175009407539696769 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (527681587620631295844530749895916531894532033125521529122724235778550143557937827943146937455765156295465865185272953234812578009302669964390341590320538569525079626337347 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P07AtanShifted.lo) = N3.frac (527681587620631295844530749895916531894532033125521529122724235778550143557937827943146937455765156295465865185272953234812578009302669964390341590320538569525079626337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G036082P07AtanPositive.lo = N3.frac (527681587620292999435100521123882541419265948199768206204925202404426164218634111524214749849125430077465436737875746708305323004653462533572223528101470572369779534476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0dcc26e199447de
  have hBridge46 : q11EdgeS001G036082P07AtanPositive.hi = N3.frac (527681587620631295844530749895916531894532033125521529122724235778550143557937827943146937455765156295465865185272953234812578009302669964390341590320538569525079626337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_586ff6978bc626e0
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (527681587620292999435100521123882541419265948199768206204925202404426164218634111524214749849125430077465436737875746708305323004653462533572223528101470572369779534476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (527681587620292999435100521123882541419265948199768206204925202404426164218634111524214749849125430077465436737875746708305323004653462533572223528101470572369779534476221 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G036082P07AtanShifted.hi) = q11EdgeS001G036082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (527681587620631295844530749895916531894532033125521529122724235778550143557937827943146937455765156295465865185272953234812578009302669964390341590320538569525079626337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (527681587620631295844530749895916531894532033125521529122724235778550143557937827943146937455765156295465865185272953234812578009302669964390341590320538569525079626337347 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G036082P07AtanShifted.lo) = q11EdgeS001G036082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G036082P07AtanValue_exact : atanI q11EdgeS001G036082P07AtanArgument = q11EdgeS001G036082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G036082P07AtanArgument q11EdgeS001G036082P07AtanMagnitude q11EdgeS001G036082P07AtanPositive q11EdgeS001G036082P07AtanValue
    q11EdgeS001G036082P07AtanMagnitude_exact q11EdgeS001G036082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P07AtanArgument = N3.frac (3117675139994496107) (328417040234375000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (328417040234375000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 328417040234374999 rfl
  have hInt7 : (0 : Int) * 328417040234375000 ≤ (3117675139994496107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3117675139994496107 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G036082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G036082P07AtanPositive.lo = N3.frac (527681587620292999435100521123882541419265948199768206204925202404426164218634111524214749849125430077465436737875746708305323004653462533572223528101470572369779534476221) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c0dcc26e199447de
  have hBridge10 : q11EdgeS001G036082P07AtanPositive.hi = N3.frac (527681587620631295844530749895916531894532033125521529122724235778550143557937827943146937455765156295465865185272953234812578009302669964390341590320538569525079626337347) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_586ff6978bc626e0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1611711452367 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (527681587620292999435100521123882541419265948199768206204925202404426164218634111524214749849125430077465436737875746708305323004653462533572223528101470572369779534476221 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 146779448900032886798168330094551345232605717701480368937892044381349779151731678756963332140378193235226702030680787105059893102886234670071114359860305742201263275114496 rfl
  have hInt13 : (527681587620292999435100521123882541419265948199768206204925202404426164218634111524214749849125430077465436737875746708305323004653462533572223528101470572369779534476221 : Int) * 1099511627776 < ((1611711452367 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 213205609529365820562046830778493585948055026839559312317661812249241887984617357680333790195608996117462972496970441895453269302166029807680798543614894257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G036082P07AtanPositive.lo) = N3.frac (1611711452367) 1099511627776 := root129_rdn_cert (1611711452367 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1611711452369 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (527681587620631295844530749895916531894532033125521529122724235778550143557937827943146937455765156295465865185272953234812578009302669964390341590320538569525079626337347 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 158755226274041173277115663082199317493637157550621716104744309143180366241809781456725169345026317945655965898272400139919240824937868175753501714237247210190240871350271 rfl
  have hInt17 : (527681587620631295844530749895916531894532033125521529122724235778550143557937827943146937455765156295465865185272953234812578009302669964390341590320538569525079626337347 : Int) * 1099511627776 ≤ (1611711452369 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 201229832155357534083099497790845613687023586990417965150809547487411300894539254980571952990960871407033708629378828860593921580114396301998411189237952789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G036082P07AtanPositive.hi) = N3.frac (1611711452369) 1099511627776 := root129_rup_cert (1611711452369 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G036082P07AtanValue.lo = N3.frac (1611711452367) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G036082P07AtanValue.hi = N3.frac (1611711452369) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1611711452367 : Int) * 1099511627776 = (1611711452367 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G036082P07AtanPositive.lo) = q11EdgeS001G036082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1611711452369 : Int) * 1099511627776 = (1611711452369 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G036082P07AtanPositive.hi) = q11EdgeS001G036082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G036082P07 : EV := ⟨⟨((-52384438691 : Rat) / 68719476736), ((-838151019053 : Rat) / 1099511627776)⟩, ⟨((135562309593 : Rat) / 549755813888), ((542249238375 : Rat) / 2199023255552)⟩, ⟨((1611711452367 : Rat) / 1099511627776), ((1611711452369 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G036082P07AtU_exact : edge q11EdgeS001G036082P07U q11EdgeS001G036082Y = q11EdgeS001G036082P07 := by
  refine q11Edge082_exact q11EdgeS001G036082P07U q11EdgeS001G036082Y q11EdgeS001G036082P07LogArgument q11EdgeS001G036082P07AtanArgument q11EdgeS001G036082P07LogValue q11EdgeS001G036082P07AtanValue q11EdgeS001G036082P07
    q11EdgeS001G036082P07LogArgument_exact q11EdgeS001G036082P07AtanArgument_exact q11EdgeS001G036082P07LogValue_exact q11EdgeS001G036082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G036082P07U = N3.frac (3117675139994496107) (2449830676564855625) := rfl
  have hBridge5 : q11EdgeS001G036082Y = N3.frac (525467264375000) (3919729082503769) := rfl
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
  have hInt17 : 0 < (2449830676564855625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2449830676564855624 rfl
  have hInt18 : (0 : Int) * 2449830676564855625 ≤ (3117675139994496107 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3117675139994496107 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G036082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3919729082503769 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3919729082503768 rfl
  have hInt22 : (0 : Int) * 3919729082503769 ≤ (525467264375000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 525467264375000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G036082P07LogValue.lo = N3.frac (135562309593) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G036082P07LogValue.hi = N3.frac (542249238375) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (135562309593 : Int) * (549755813888 : Int) = (135562309593 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P07LogValue.lo) = N3.frac (135562309593) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (542249238375 : Int) * (2199023255552 : Int) = (542249238375 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P07LogValue.hi) = N3.frac (542249238375) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G036082P07AtanValue.lo = N3.frac (1611711452367) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G036082P07AtanValue.hi = N3.frac (1611711452369) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((135562309593 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-414193504295 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P07LogValue.lo) - (1 : Rat)) = N3.frac (-414193504295) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2449830676564855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (269361731496540378427817984000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3117675139994496107 : Int) * (-414193504295 : Int) * (269361731496540378427817984000 : Int) = (-258264158297545009914213055913 : Int) * 2449830676564855625 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P07LogValue.lo) - (1 : Rat))) = N3.frac (-258264158297545009914213055913) (269361731496540378427817984000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (525467264375000 : Int) * (1611711452367 : Int) * (538723462993080756855635968 : Int) = (105862700979643201065703125 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G036082Y * q11EdgeS001G036082P07AtanValue.lo) = N3.frac (105862700979643201065703125) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (269361731496540378427817984000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (269361731496540378427817984000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-258264158297545009914213055913 : Int) * 538723462993080756855635968 + (105862700979643201065703125 : Int) * 269361731496540378427817984000) * (269361731496540378427817984000 : Int) = (-205332807807723409381361493413 : Int) * 269361731496540378427817984000 * 538723462993080756855635968 := rfl
  have hBridge57 : ((q11EdgeS001G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P07AtanValue.lo)) = N3.frac (-205332807807723409381361493413) (269361731496540378427817984000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((542249238375 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1656774017177 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P07LogValue.hi) - (1 : Rat)) = N3.frac (-1656774017177) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2449830676564855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5387234629930807568556359680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3117675139994496107 : Int) * (-1656774017177 : Int) * (5387234629930807568556359680000 : Int) = (-5165283165941547172864277629939 : Int) * 2449830676564855625 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P07LogValue.hi) - (1 : Rat))) = N3.frac (-5165283165941547172864277629939) (5387234629930807568556359680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3919729082503769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (525467264375000 : Int) * (1611711452369 : Int) * (538723462993080756855635968 : Int) = (105862700979774567881796875 : Int) * 3919729082503769 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G036082Y * q11EdgeS001G036082P07AtanValue.hi) = N3.frac (105862700979774567881796875) (538723462993080756855635968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5387234629930807568556359680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538723462993080756855635968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5387234629930807568556359680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-5165283165941547172864277629939 : Int) * 538723462993080756855635968 + (105862700979774567881796875 : Int) * 5387234629930807568556359680000) * (5387234629930807568556359680000 : Int) = (-4106656156143801494046308879939 : Int) * 5387234629930807568556359680000 * 538723462993080756855635968 := rfl
  have hBridge77 : ((q11EdgeS001G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P07AtanValue.hi)) = N3.frac (-4106656156143801494046308879939) (5387234629930807568556359680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (269361731496540378427817984000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-838151019056 : Int) * 269361731496540378427817984000 ≤ (-205332807807723409381361493413 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27442244046317650469571264512 rfl
  have hInt80 : (-205332807807723409381361493413 : Int) * 1099511627776 < ((-838151019056 : Int)+1) * 269361731496540378427817984000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 241919487450222727958246719487 rfl
  have hBridge81 : (rdn ((q11EdgeS001G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P07AtanValue.lo))) = N3.frac (-838151019056) 1099511627776 := root129_rdn_cert (-838151019056 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5387234629930807568556359680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-838151019053 : Int)-1) * 5387234629930807568556359680000 < (-4106656156143801494046308879939 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1502529243210984118344101134335 rfl
  have hInt84 : (-4106656156143801494046308879939 : Int) * 1099511627776 ≤ (-838151019053 : Int) * 5387234629930807568556359680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3884705386719823450212258545664 rfl
  have hBridge85 : (rup ((q11EdgeS001G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P07AtanValue.hi))) = N3.frac (-838151019053) 1099511627776 := root129_rup_cert (-838151019053 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G036082P07.g.lo = N3.frac (-52384438691) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-838151019056 : Int) * 68719476736 = (-52384438691 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P07AtanValue.lo))) = q11EdgeS001G036082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G036082P07.g.hi = N3.frac (-838151019053) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-838151019053 : Int) * 1099511627776 = (-838151019053 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G036082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G036082Y * q11EdgeS001G036082P07AtanValue.hi))) = q11EdgeS001G036082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G036082P07.l.lo = N3.frac (135562309593) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (135562309593 : Int) * 549755813888 = (135562309593 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P07LogValue.lo) = q11EdgeS001G036082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G036082P07.l.hi = N3.frac (542249238375) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (542249238375 : Int) * 2199023255552 = (542249238375 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G036082P07LogValue.hi) = q11EdgeS001G036082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G036082P07.a.lo = N3.frac (1611711452367) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1611711452367 : Int) * 1099511627776 = (1611711452367 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G036082P07AtanValue.lo = q11EdgeS001G036082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G036082P07.a.hi = N3.frac (1611711452369) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1611711452369 : Int) * 1099511627776 = (1611711452369 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G036082P07AtanValue.hi = q11EdgeS001G036082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G036082P07_exact : edge (q11EdgeS001G036082X - pinnedEdge 7) q11EdgeS001G036082Y = q11EdgeS001G036082P07 := by
  rw [q11EdgeS001G036082P07U_exact]
  exact q11EdgeS001G036082P07AtU_exact

end Li2Lean.P0.Q11Data
end
