/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G038.Coordinates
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
def q11EdgeS000G038082P03U : Rat := ((139119035631885296271 : Rat) / 78193162239570051250)
def q11EdgeS000G038082P03LogArgument : Rat := ((19382031825187122707610030238489446505441 : Rat) / 6114170621023723712872914455927626562500)
def q11EdgeS000G038082P03AtanArgument : Rat := ((139119035631885296271 : Rat) / 5284482003125000000)
theorem q11EdgeS000G038082P03U_exact : q11EdgeS000G038082X - pinnedEdge 3 = q11EdgeS000G038082P03U := by
  have hBridge1 : q11EdgeS000G038082X = N3.frac (751959048126466313209) (312772648958280205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (312772648958280205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (78193162239570051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751959048126466313209 : Int) * 32 - (20 : Int) * 312772648958280205000) * (78193162239570051250 : Int) = (139119035631885296271 : Int) * 312772648958280205000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G038082X - pinnedEdge 3) = N3.frac (139119035631885296271) (78193162239570051250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G038082P03U = N3.frac (139119035631885296271) (78193162239570051250) := rfl
  have hInt9 : (78193162239570051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (78193162239570051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (139119035631885296271 : Int) * 78193162239570051250 = (139119035631885296271 : Int) * 78193162239570051250 := rfl
  have hBridge12 : (q11EdgeS000G038082X - pinnedEdge 3) = q11EdgeS000G038082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G038082P03LogArgument_exact : q11EdgeS000G038082P03U ^ 2 + q11EdgeS000G038082Y ^ 2 = q11EdgeS000G038082P03LogArgument := by
  have hBridge1 : q11EdgeS000G038082P03U = N3.frac (139119035631885296271) (78193162239570051250) := rfl
  have hInt2 : (78193162239570051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (78193162239570051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6114170621023723712872914455927626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (139119035631885296271 : Int) * (139119035631885296271 : Int) * (6114170621023723712872914455927626562500 : Int) = (19354106075145770695100264613489446505441 : Int) * 78193162239570051250 * 78193162239570051250 := rfl
  have hBridge6 : (q11EdgeS000G038082P03U * q11EdgeS000G038082P03U) = N3.frac (19354106075145770695100264613489446505441) (6114170621023723712872914455927626562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03U ^ 2) = (q11EdgeS000G038082P03U * q11EdgeS000G038082P03U) := pow_two q11EdgeS000G038082P03U
  have hBridge8 : (q11EdgeS000G038082P03U ^ 2) = N3.frac (19354106075145770695100264613489446505441) (6114170621023723712872914455927626562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt10 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4227585602500000 : Int) * (4227585602500000 : Int) * (3913069197455183176238665251793681 : Int) = (17872480026465288006250000000000 : Int) * 62554529791656041 * 62554529791656041 := rfl
  have hBridge14 : (q11EdgeS000G038082Y * q11EdgeS000G038082Y) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G038082Y ^ 2) = (q11EdgeS000G038082Y * q11EdgeS000G038082Y) := pow_two q11EdgeS000G038082Y
  have hBridge16 : (q11EdgeS000G038082Y ^ 2) = N3.frac (17872480026465288006250000000000) (3913069197455183176238665251793681) := hBridge15.trans hBridge14
  have hInt17 : (6114170621023723712872914455927626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3913069197455183176238665251793681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6114170621023723712872914455927626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((19354106075145770695100264613489446505441 : Int) * 3913069197455183176238665251793681 + (17872480026465288006250000000000 : Int) * 6114170621023723712872914455927626562500) * (6114170621023723712872914455927626562500 : Int) = (19382031825187122707610030238489446505441 : Int) * 6114170621023723712872914455927626562500 * 3913069197455183176238665251793681 := rfl
  have hBridge21 : ((q11EdgeS000G038082P03U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = N3.frac (19382031825187122707610030238489446505441) (6114170621023723712872914455927626562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G038082P03LogArgument = N3.frac (19382031825187122707610030238489446505441) (6114170621023723712872914455927626562500) := rfl
  have hInt23 : (6114170621023723712872914455927626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6114170621023723712872914455927626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (19382031825187122707610030238489446505441 : Int) * 6114170621023723712872914455927626562500 = (19382031825187122707610030238489446505441 : Int) * 6114170621023723712872914455927626562500 := rfl
  have hBridge26 : ((q11EdgeS000G038082P03U ^ 2) + (q11EdgeS000G038082Y ^ 2)) = q11EdgeS000G038082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G038082P03AtanArgument_exact : q11EdgeS000G038082P03U / q11EdgeS000G038082Y = q11EdgeS000G038082P03AtanArgument := by
  have hBridge1 : q11EdgeS000G038082P03U = N3.frac (139119035631885296271) (78193162239570051250) := rfl
  have hBridge2 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
  have hInt3 : (78193162239570051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5284482003125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4227585602500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (139119035631885296271 : Int) * 62554529791656041 * (5284482003125000000 : Int) = (139119035631885296271 : Int) * 78193162239570051250 * (4227585602500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G038082P03U / q11EdgeS000G038082Y) = N3.frac (139119035631885296271) (5284482003125000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G038082P03AtanArgument = N3.frac (139119035631885296271) (5284482003125000000) := rfl
  have hInt10 : (5284482003125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5284482003125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (139119035631885296271 : Int) * 5284482003125000000 = (139119035631885296271 : Int) * 5284482003125000000 := rfl
  have hBridge13 : (q11EdgeS000G038082P03U / q11EdgeS000G038082Y) = q11EdgeS000G038082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G038082P03LogK : Int := 2
def q11EdgeS000G038082P03LogDown : Rat := ((435683976671 : Rat) / 549755813888)
def q11EdgeS000G038082P03LogUp : Rat := ((871367953343 : Rat) / 1099511627776)
def q11EdgeS000G038082P03LogY : Rat := ((-114071837217 : Rat) / 985439790559)
theorem q11EdgeS000G038082P03LogK_exact : logRed q11EdgeS000G038082P03LogArgument = q11EdgeS000G038082P03LogK := by
  have hBridge1 : q11EdgeS000G038082P03LogArgument = N3.frac (19382031825187122707610030238489446505441) (6114170621023723712872914455927626562500) := rfl
  have hInt2 : (6114170621023723712872914455927626562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-778170423595226366927503141800562785839 : Int) * 19382031825187122707610030238489446505441 + (2466814364597611664003427821148898689108 : Int) * 6114170621023723712872914455927626562500 = 1 := rfl
  have hBridge4 : q11EdgeS000G038082P03LogArgument.num = (19382031825187122707610030238489446505441 : Int) ∧ q11EdgeS000G038082P03LogArgument.den = (6114170621023723712872914455927626562500 : Nat) := N3.canonical hInt2 (-778170423595226366927503141800562785839) (2466814364597611664003427821148898689108) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 19382031825187122707610030238489446505441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (19382031825187122707610030238489446505441 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 19382031825187122707610030238489446505441 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6114170621023723712872914455927626562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6114170621023723712872914455927626562500 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6114170621023723712872914455927626562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6114170621023723712872914455927626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12228341242047447425745828911855253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (19382031825187122707610030238489446505441 : Int) * 1 * (12228341242047447425745828911855253125000 : Int) = (19382031825187122707610030238489446505441 : Int) * 6114170621023723712872914455927626562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G038082P03LogArgument / pow2z (1 : Int)) = N3.frac (19382031825187122707610030238489446505441) (12228341242047447425745828911855253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (12228341242047447425745828911855253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12228341242047447425745828911855253124999 rfl
  have hInt41 : (4 : Int) * 12228341242047447425745828911855253125000 < (19382031825187122707610030238489446505441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9232730507371578419846775068047327016322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G038082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G038082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G038082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 19382031825187122707610030238489446505441 : Int) - (Nat.log2 6114170621023723712872914455927626562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G038082P03LogArgument (1) he hBridge42
theorem q11EdgeS000G038082P03LogDown_exact : rdn (q11EdgeS000G038082P03LogArgument / pow2z q11EdgeS000G038082P03LogK) = q11EdgeS000G038082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G038082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P03LogArgument = N3.frac (19382031825187122707610030238489446505441) (6114170621023723712872914455927626562500) := rfl
  have hInt10 : (6114170621023723712872914455927626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19382031825187122707610030238489446505441 : Int) * 1 * (24456682484094894851491657823710506250000 : Int) = (19382031825187122707610030238489446505441 : Int) * 6114170621023723712872914455927626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P03LogArgument / pow2z q11EdgeS000G038082P03LogK) = N3.frac (19382031825187122707610030238489446505441) (24456682484094894851491657823710506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24456682484094894851491657823710506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (871367953342 : Int) * 24456682484094894851491657823710506250000 ≤ (19382031825187122707610030238489446505441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16820569983177936512907143229509363229216 rfl
  have hInt18 : (19382031825187122707610030238489446505441 : Int) * 1099511627776 < ((871367953342 : Int)+1) * 24456682484094894851491657823710506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7636112500916958338584514594201143020783 rfl
  have hBridge19 : (rdn (q11EdgeS000G038082P03LogArgument / pow2z q11EdgeS000G038082P03LogK)) = N3.frac (871367953342) 1099511627776 := root129_rdn_cert (871367953342 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P03LogDown = N3.frac (435683976671) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871367953342 : Int) * 549755813888 = (435683976671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G038082P03LogArgument / pow2z q11EdgeS000G038082P03LogK)) = q11EdgeS000G038082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P03LogUp_exact : rup (q11EdgeS000G038082P03LogArgument / pow2z q11EdgeS000G038082P03LogK) = q11EdgeS000G038082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G038082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS000G038082P03LogK]
  have hBridge8 : pow2z q11EdgeS000G038082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P03LogArgument = N3.frac (19382031825187122707610030238489446505441) (6114170621023723712872914455927626562500) := rfl
  have hInt10 : (6114170621023723712872914455927626562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (24456682484094894851491657823710506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19382031825187122707610030238489446505441 : Int) * 1 * (24456682484094894851491657823710506250000 : Int) = (19382031825187122707610030238489446505441 : Int) * 6114170621023723712872914455927626562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P03LogArgument / pow2z q11EdgeS000G038082P03LogK) = N3.frac (19382031825187122707610030238489446505441) (24456682484094894851491657823710506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (24456682484094894851491657823710506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((871367953343 : Int)-1) * 24456682484094894851491657823710506250000 < (19382031825187122707610030238489446505441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16820569983177936512907143229509363229215 rfl
  have hInt18 : (19382031825187122707610030238489446505441 : Int) * 1099511627776 ≤ (871367953343 : Int) * 24456682484094894851491657823710506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7636112500916958338584514594201143020784 rfl
  have hBridge19 : (rup (q11EdgeS000G038082P03LogArgument / pow2z q11EdgeS000G038082P03LogK)) = N3.frac (871367953343) 1099511627776 := root129_rup_cert (871367953343 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G038082P03LogUp = N3.frac (871367953343) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871367953343 : Int) * 1099511627776 = (871367953343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G038082P03LogArgument / pow2z q11EdgeS000G038082P03LogK)) = q11EdgeS000G038082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G038082P03LogY_exact : logCoordinate q11EdgeS000G038082P03LogDown = q11EdgeS000G038082P03LogY := by
  have hBridge1 : q11EdgeS000G038082P03LogDown = N3.frac (435683976671) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((435683976671 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-114071837217 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G038082P03LogDown - (1 : Rat)) = N3.frac (-114071837217) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((435683976671 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (985439790559 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G038082P03LogDown + (1 : Rat)) = N3.frac (985439790559) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-114071837217 : Int) * 549755813888 * (985439790559 : Int) = (-114071837217 : Int) * 549755813888 * (985439790559 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G038082P03LogDown - (1 : Rat)) / (q11EdgeS000G038082P03LogDown + (1 : Rat))) = N3.frac (-114071837217) (985439790559) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G038082P03LogDown = ((q11EdgeS000G038082P03LogDown - (1 : Rat)) / (q11EdgeS000G038082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G038082P03LogDown = N3.frac (-114071837217) (985439790559) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hInt23 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-114071837217 : Int) * 985439790559 = (-114071837217 : Int) * 985439790559 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G038082P03LogDown = q11EdgeS000G038082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G038082P03LogH0 : Rat := ((47710591781976450794289224424704204742909735958875379980176870720303446709528161105819997487265725389756300089476878804116 : Rat) / 47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055)
def q11EdgeS000G038082P03LogH1 : Rat := ((49307688881972599296046608289532930411492465943793147521078164374874138137656249557290486833953047 : Rat) / 146731953583511052855703947155598853698755824634478643530914804633468462915042566582879884713452965)
def q11EdgeS000G038082P03LogH2 : Rat := ((10170764661916562613329585031802746567303244668244412033534248099278985376 : Rat) / 50366672063365884068658152637388590770640591242009074706704174613274235255)
def q11EdgeS000G038082P03LogH3 : Rat := ((1497500364245297252981901585168566775081185835985 : Rat) / 10373207441669529507872682585457301157695766168971)
def q11EdgeS000G038082P03LogH4 : Rat := ((10799118845401179357603092 : Rat) / 96138066500879612767715619)
def q11EdgeS000G038082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P03LogP1 : Rat := ((13012384046061746305089 : Rat) / 971091580816965785532481)
def q11EdgeS000G038082P03LogP2 : Rat := ((169322138562202263386482917026380143867297921 : Rat) / 943018858333593591624789325950663741608706015361)
def q11EdgeS000G038082P03LogP3 : Rat := ((2203284694471857127141343914324398853703409749373890255760121419969 : Rat) / 915757673879379710339239138861610741284374386218346812849166811150440641)
def q11EdgeS000G038082P03LogP4 : Rat := ((28669986607277622766148200579650886996230284847490960668912280822690450111371089770922241 : Rat) / 889284567172794259731539073670296083022762573542294809278271543233142199485106464138665967960321)
def q11EdgeS000G038082P03LogP5 : Rat := ((373064876329343271714983742217298393093875311005105617698462201844281325035220780167165816832056857813681584449 : Rat) / 863576756131959975679864883540031591125721611642202590514480120073133443962595987359933863726466063695689487902464686401)
def q11EdgeS000G038082P03LogP6 : Rat := ((4854463444893944808193319190476073085915803913149448439855090804719635135345258961100471603944689338926204764226127577285688871960961 : Rat) / 838612117268972364220660023745189174161396599310876660123752060657956354410661408540336115247644138083408060690536657874581103748164088464490881)
theorem q11EdgeS000G038082P03LogH6_exact : hsum (q11EdgeS000G038082P03LogY ^ 2) 6 0 = q11EdgeS000G038082P03LogH6 := by
  have hBridge1 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hInt2 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114071837217 : Int) * (-114071837217 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 985439790559 * 985439790559 := rfl
  have hBridge6 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03LogY ^ 2) = (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) := pow_two q11EdgeS000G038082P03LogY
  have hBridge8 : (q11EdgeS000G038082P03LogY ^ 2) = N3.frac (13012384046061746305089) (971091580816965785532481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G038082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G038082P03LogH5_exact : hsum (q11EdgeS000G038082P03LogY ^ 2) 5 1 = q11EdgeS000G038082P03LogH5 := by
  have hBridge1 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hInt2 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114071837217 : Int) * (-114071837217 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 985439790559 * 985439790559 := rfl
  have hBridge6 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03LogY ^ 2) = (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) := pow_two q11EdgeS000G038082P03LogY
  have hBridge8 : (q11EdgeS000G038082P03LogY ^ 2) = N3.frac (13012384046061746305089) (971091580816965785532481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13012384046061746305089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 971091580816965785532481 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH6)) = q11EdgeS000G038082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P03LogY ^ 2) 5 0 q11EdgeS000G038082P03LogH6 q11EdgeS000G038082P03LogH5 q11EdgeS000G038082P03LogH6_exact hBridge32
theorem q11EdgeS000G038082P03LogH4_exact : hsum (q11EdgeS000G038082P03LogY ^ 2) 4 2 = q11EdgeS000G038082P03LogH4 := by
  have hBridge1 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hInt2 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114071837217 : Int) * (-114071837217 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 985439790559 * 985439790559 := rfl
  have hBridge6 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03LogY ^ 2) = (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) := pow_two q11EdgeS000G038082P03LogY
  have hBridge8 : (q11EdgeS000G038082P03LogY ^ 2) = N3.frac (13012384046061746305089) (971091580816965785532481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P03LogH4 = N3.frac (10799118845401179357603092) (96138066500879612767715619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10682007388986623640857291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13012384046061746305089 : Int) * (1 : Int) * (10682007388986623640857291 : Int) = (13012384046061746305089 : Int) * 971091580816965785532481 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH5) = N3.frac (13012384046061746305089) (10682007388986623640857291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10682007388986623640857291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (96138066500879612767715619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10682007388986623640857291 + (13012384046061746305089 : Int) * 9) * (96138066500879612767715619 : Int) = (10799118845401179357603092 : Int) * 9 * 10682007388986623640857291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH5)) = N3.frac (10799118845401179357603092) (96138066500879612767715619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (96138066500879612767715619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (96138066500879612767715619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10799118845401179357603092 : Int) * 96138066500879612767715619 = (10799118845401179357603092 : Int) * 96138066500879612767715619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH5)) = q11EdgeS000G038082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P03LogY ^ 2) 4 1 q11EdgeS000G038082P03LogH5 q11EdgeS000G038082P03LogH4 q11EdgeS000G038082P03LogH5_exact hBridge32
theorem q11EdgeS000G038082P03LogH3_exact : hsum (q11EdgeS000G038082P03LogY ^ 2) 3 3 = q11EdgeS000G038082P03LogH3 := by
  have hBridge1 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hInt2 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114071837217 : Int) * (-114071837217 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 985439790559 * 985439790559 := rfl
  have hBridge6 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03LogY ^ 2) = (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) := pow_two q11EdgeS000G038082P03LogY
  have hBridge8 : (q11EdgeS000G038082P03LogY ^ 2) = N3.frac (13012384046061746305089) (971091580816965785532481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P03LogH3 = N3.frac (1497500364245297252981901585168566775081185835985) (10373207441669529507872682585457301157695766168971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P03LogH4 = N3.frac (10799118845401179357603092) (96138066500879612767715619) := rfl
  have hInt19 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (96138066500879612767715619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10373207441669529507872682585457301157695766168971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13012384046061746305089 : Int) * (10799118845401179357603092 : Int) * (10373207441669529507872682585457301157695766168971 : Int) = (15613586863935894714375501531809466838933526132 : Int) * 971091580816965785532481 * 96138066500879612767715619 := rfl
  have hBridge23 : ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH4) = N3.frac (15613586863935894714375501531809466838933526132) (10373207441669529507872682585457301157695766168971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10373207441669529507872682585457301157695766168971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10373207441669529507872682585457301157695766168971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10373207441669529507872682585457301157695766168971 + (15613586863935894714375501531809466838933526132 : Int) * 7) * (10373207441669529507872682585457301157695766168971 : Int) = (1497500364245297252981901585168566775081185835985 : Int) * 7 * 10373207441669529507872682585457301157695766168971 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH4)) = N3.frac (1497500364245297252981901585168566775081185835985) (10373207441669529507872682585457301157695766168971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10373207441669529507872682585457301157695766168971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10373207441669529507872682585457301157695766168971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1497500364245297252981901585168566775081185835985 : Int) * 10373207441669529507872682585457301157695766168971 = (1497500364245297252981901585168566775081185835985 : Int) * 10373207441669529507872682585457301157695766168971 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH4)) = q11EdgeS000G038082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P03LogY ^ 2) 3 2 q11EdgeS000G038082P03LogH4 q11EdgeS000G038082P03LogH3 q11EdgeS000G038082P03LogH4_exact hBridge32
theorem q11EdgeS000G038082P03LogH2_exact : hsum (q11EdgeS000G038082P03LogY ^ 2) 2 4 = q11EdgeS000G038082P03LogH2 := by
  have hBridge1 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hInt2 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114071837217 : Int) * (-114071837217 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 985439790559 * 985439790559 := rfl
  have hBridge6 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03LogY ^ 2) = (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) := pow_two q11EdgeS000G038082P03LogY
  have hBridge8 : (q11EdgeS000G038082P03LogY ^ 2) = N3.frac (13012384046061746305089) (971091580816965785532481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P03LogH2 = N3.frac (10170764661916562613329585031802746567303244668244412033534248099278985376) (50366672063365884068658152637388590770640591242009074706704174613274235255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P03LogH3 = N3.frac (1497500364245297252981901585168566775081185835985) (10373207441669529507872682585457301157695766168971) := rfl
  have hInt19 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10373207441669529507872682585457301157695766168971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10073334412673176813731630527477718154128118248401814941340834922654847051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13012384046061746305089 : Int) * (1497500364245297252981901585168566775081185835985 : Int) * (10073334412673176813731630527477718154128118248401814941340834922654847051 : Int) = (19486049848677159919590900865005682635025283968519418438682635324827665 : Int) * 971091580816965785532481 * 10373207441669529507872682585457301157695766168971 := rfl
  have hBridge23 : ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH3) = N3.frac (19486049848677159919590900865005682635025283968519418438682635324827665) (10073334412673176813731630527477718154128118248401814941340834922654847051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10073334412673176813731630527477718154128118248401814941340834922654847051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50366672063365884068658152637388590770640591242009074706704174613274235255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10073334412673176813731630527477718154128118248401814941340834922654847051 + (19486049848677159919590900865005682635025283968519418438682635324827665 : Int) * 5) * (50366672063365884068658152637388590770640591242009074706704174613274235255 : Int) = (10170764661916562613329585031802746567303244668244412033534248099278985376 : Int) * 5 * 10073334412673176813731630527477718154128118248401814941340834922654847051 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH3)) = N3.frac (10170764661916562613329585031802746567303244668244412033534248099278985376) (50366672063365884068658152637388590770640591242009074706704174613274235255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50366672063365884068658152637388590770640591242009074706704174613274235255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50366672063365884068658152637388590770640591242009074706704174613274235255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10170764661916562613329585031802746567303244668244412033534248099278985376 : Int) * 50366672063365884068658152637388590770640591242009074706704174613274235255 = (10170764661916562613329585031802746567303244668244412033534248099278985376 : Int) * 50366672063365884068658152637388590770640591242009074706704174613274235255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH3)) = q11EdgeS000G038082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P03LogY ^ 2) 2 3 q11EdgeS000G038082P03LogH3 q11EdgeS000G038082P03LogH2 q11EdgeS000G038082P03LogH3_exact hBridge32
theorem q11EdgeS000G038082P03LogH1_exact : hsum (q11EdgeS000G038082P03LogY ^ 2) 1 5 = q11EdgeS000G038082P03LogH1 := by
  have hBridge1 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hInt2 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114071837217 : Int) * (-114071837217 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 985439790559 * 985439790559 := rfl
  have hBridge6 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03LogY ^ 2) = (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) := pow_two q11EdgeS000G038082P03LogY
  have hBridge8 : (q11EdgeS000G038082P03LogY ^ 2) = N3.frac (13012384046061746305089) (971091580816965785532481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P03LogH1 = N3.frac (49307688881972599296046608289532930411492465943793147521078164374874138137656249557290486833953047) (146731953583511052855703947155598853698755824634478643530914804633468462915042566582879884713452965) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P03LogH2 = N3.frac (10170764661916562613329585031802746567303244668244412033534248099278985376) (50366672063365884068658152637388590770640591242009074706704174613274235255) := rfl
  have hInt19 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50366672063365884068658152637388590770640591242009074706704174613274235255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48910651194503684285234649051866284566251941544826214510304934877822820971680855527626628237817655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13012384046061746305089 : Int) * (10170764661916562613329585031802746567303244668244412033534248099278985376 : Int) * (48910651194503684285234649051866284566251941544826214510304934877822820971680855527626628237817655 : Int) = (132345895822971670270653079222215281746841466322311003591076499017105721991798009887952865378464 : Int) * 971091580816965785532481 * 50366672063365884068658152637388590770640591242009074706704174613274235255 := rfl
  have hBridge23 : ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH2) = N3.frac (132345895822971670270653079222215281746841466322311003591076499017105721991798009887952865378464) (48910651194503684285234649051866284566251941544826214510304934877822820971680855527626628237817655) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48910651194503684285234649051866284566251941544826214510304934877822820971680855527626628237817655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (146731953583511052855703947155598853698755824634478643530914804633468462915042566582879884713452965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48910651194503684285234649051866284566251941544826214510304934877822820971680855527626628237817655 + (132345895822971670270653079222215281746841466322311003591076499017105721991798009887952865378464 : Int) * 3) * (146731953583511052855703947155598853698755824634478643530914804633468462915042566582879884713452965 : Int) = (49307688881972599296046608289532930411492465943793147521078164374874138137656249557290486833953047 : Int) * 3 * 48910651194503684285234649051866284566251941544826214510304934877822820971680855527626628237817655 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH2)) = N3.frac (49307688881972599296046608289532930411492465943793147521078164374874138137656249557290486833953047) (146731953583511052855703947155598853698755824634478643530914804633468462915042566582879884713452965) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (146731953583511052855703947155598853698755824634478643530914804633468462915042566582879884713452965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (146731953583511052855703947155598853698755824634478643530914804633468462915042566582879884713452965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49307688881972599296046608289532930411492465943793147521078164374874138137656249557290486833953047 : Int) * 146731953583511052855703947155598853698755824634478643530914804633468462915042566582879884713452965 = (49307688881972599296046608289532930411492465943793147521078164374874138137656249557290486833953047 : Int) * 146731953583511052855703947155598853698755824634478643530914804633468462915042566582879884713452965 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH2)) = q11EdgeS000G038082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P03LogY ^ 2) 1 4 q11EdgeS000G038082P03LogH2 q11EdgeS000G038082P03LogH1 q11EdgeS000G038082P03LogH2_exact hBridge32
theorem q11EdgeS000G038082P03LogH0_exact : hsum (q11EdgeS000G038082P03LogY ^ 2) 0 6 = q11EdgeS000G038082P03LogH0 := by
  have hBridge1 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hInt2 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-114071837217 : Int) * (-114071837217 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 985439790559 * 985439790559 := rfl
  have hBridge6 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03LogY ^ 2) = (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) := pow_two q11EdgeS000G038082P03LogY
  have hBridge8 : (q11EdgeS000G038082P03LogY ^ 2) = N3.frac (13012384046061746305089) (971091580816965785532481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G038082P03LogH0 = N3.frac (47710591781976450794289224424704204742909735958875379980176870720303446709528161105819997487265725389756300089476878804116) (47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G038082P03LogH1 = N3.frac (49307688881972599296046608289532930411492465943793147521078164374874138137656249557290486833953047) (146731953583511052855703947155598853698755824634478643530914804633468462915042566582879884713452965) := rfl
  have hInt19 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (146731953583511052855703947155598853698755824634478643530914804633468462915042566582879884713452965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13012384046061746305089 : Int) * (49307688881972599296046608289532930411492465943793147521078164374874138137656249557290486833953047 : Int) * (47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055 : Int) = (213870194718652131896655830002467230995047318554237501880464116281107291585381801023634982310091886493378254841321052061 : Int) * 971091580816965785532481 * 146731953583511052855703947155598853698755824634478643530914804633468462915042566582879884713452965 := rfl
  have hBridge23 : ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH1) = N3.frac (213870194718652131896655830002467230995047318554237501880464116281107291585381801023634982310091886493378254841321052061) (47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055 + (213870194718652131896655830002467230995047318554237501880464116281107291585381801023634982310091886493378254841321052061 : Int) * 1) * (47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055 : Int) = (47710591781976450794289224424704204742909735958875379980176870720303446709528161105819997487265725389756300089476878804116 : Int) * 1 * 47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH1)) = N3.frac (47710591781976450794289224424704204742909735958875379980176870720303446709528161105819997487265725389756300089476878804116) (47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (47710591781976450794289224424704204742909735958875379980176870720303446709528161105819997487265725389756300089476878804116 : Int) * 47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055 = (47710591781976450794289224424704204742909735958875379980176870720303446709528161105819997487265725389756300089476878804116 : Int) * 47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G038082P03LogY ^ 2) * q11EdgeS000G038082P03LogH1)) = q11EdgeS000G038082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G038082P03LogY ^ 2) 0 5 q11EdgeS000G038082P03LogH1 q11EdgeS000G038082P03LogH0 q11EdgeS000G038082P03LogH1_exact hBridge32
theorem q11EdgeS000G038082P03LogP0_exact : (q11EdgeS000G038082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P03LogP0 := by
  have hBridge1 : q11EdgeS000G038082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G038082P03LogP1_exact : (q11EdgeS000G038082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P03LogP1 := by
  have hBridge1 : q11EdgeS000G038082P03LogP1 = N3.frac (13012384046061746305089) (971091580816965785532481) := rfl
  have hBridge2 : q11EdgeS000G038082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hInt4 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114071837217 : Int) * (-114071837217 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 985439790559 * 985439790559 := rfl
  have hBridge8 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P03LogY ^ 2) = (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) := pow_two q11EdgeS000G038082P03LogY
  have hBridge10 : (q11EdgeS000G038082P03LogY ^ 2) = N3.frac (13012384046061746305089) (971091580816965785532481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13012384046061746305089 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 1 * 971091580816965785532481 := rfl
  have hBridge15 : (q11EdgeS000G038082P03LogP0 * (q11EdgeS000G038082P03LogY ^ 2)) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13012384046061746305089 : Int) * 971091580816965785532481 = (13012384046061746305089 : Int) * 971091580816965785532481 := rfl
  have hBridge19 : (q11EdgeS000G038082P03LogP0 * (q11EdgeS000G038082P03LogY ^ 2)) = q11EdgeS000G038082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P03LogY ^ 2) 0 q11EdgeS000G038082P03LogP0 q11EdgeS000G038082P03LogP1 q11EdgeS000G038082P03LogP0_exact hBridge19
theorem q11EdgeS000G038082P03LogP2_exact : (q11EdgeS000G038082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P03LogP2 := by
  have hBridge1 : q11EdgeS000G038082P03LogP2 = N3.frac (169322138562202263386482917026380143867297921) (943018858333593591624789325950663741608706015361) := rfl
  have hBridge2 : q11EdgeS000G038082P03LogP1 = N3.frac (13012384046061746305089) (971091580816965785532481) := rfl
  have hBridge3 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hInt4 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114071837217 : Int) * (-114071837217 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 985439790559 * 985439790559 := rfl
  have hBridge8 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P03LogY ^ 2) = (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) := pow_two q11EdgeS000G038082P03LogY
  have hBridge10 : (q11EdgeS000G038082P03LogY ^ 2) = N3.frac (13012384046061746305089) (971091580816965785532481) := hBridge9.trans hBridge8
  have hInt11 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (943018858333593591624789325950663741608706015361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13012384046061746305089 : Int) * (13012384046061746305089 : Int) * (943018858333593591624789325950663741608706015361 : Int) = (169322138562202263386482917026380143867297921 : Int) * 971091580816965785532481 * 971091580816965785532481 := rfl
  have hBridge15 : (q11EdgeS000G038082P03LogP1 * (q11EdgeS000G038082P03LogY ^ 2)) = N3.frac (169322138562202263386482917026380143867297921) (943018858333593591624789325950663741608706015361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (943018858333593591624789325950663741608706015361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (943018858333593591624789325950663741608706015361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (169322138562202263386482917026380143867297921 : Int) * 943018858333593591624789325950663741608706015361 = (169322138562202263386482917026380143867297921 : Int) * 943018858333593591624789325950663741608706015361 := rfl
  have hBridge19 : (q11EdgeS000G038082P03LogP1 * (q11EdgeS000G038082P03LogY ^ 2)) = q11EdgeS000G038082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P03LogY ^ 2) 1 q11EdgeS000G038082P03LogP1 q11EdgeS000G038082P03LogP2 q11EdgeS000G038082P03LogP1_exact hBridge19
theorem q11EdgeS000G038082P03LogP3_exact : (q11EdgeS000G038082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P03LogP3 := by
  have hBridge1 : q11EdgeS000G038082P03LogP3 = N3.frac (2203284694471857127141343914324398853703409749373890255760121419969) (915757673879379710339239138861610741284374386218346812849166811150440641) := rfl
  have hBridge2 : q11EdgeS000G038082P03LogP2 = N3.frac (169322138562202263386482917026380143867297921) (943018858333593591624789325950663741608706015361) := rfl
  have hBridge3 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hInt4 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114071837217 : Int) * (-114071837217 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 985439790559 * 985439790559 := rfl
  have hBridge8 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P03LogY ^ 2) = (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) := pow_two q11EdgeS000G038082P03LogY
  have hBridge10 : (q11EdgeS000G038082P03LogY ^ 2) = N3.frac (13012384046061746305089) (971091580816965785532481) := hBridge9.trans hBridge8
  have hInt11 : (943018858333593591624789325950663741608706015361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (915757673879379710339239138861610741284374386218346812849166811150440641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (169322138562202263386482917026380143867297921 : Int) * (13012384046061746305089 : Int) * (915757673879379710339239138861610741284374386218346812849166811150440641 : Int) = (2203284694471857127141343914324398853703409749373890255760121419969 : Int) * 943018858333593591624789325950663741608706015361 * 971091580816965785532481 := rfl
  have hBridge15 : (q11EdgeS000G038082P03LogP2 * (q11EdgeS000G038082P03LogY ^ 2)) = N3.frac (2203284694471857127141343914324398853703409749373890255760121419969) (915757673879379710339239138861610741284374386218346812849166811150440641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (915757673879379710339239138861610741284374386218346812849166811150440641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (915757673879379710339239138861610741284374386218346812849166811150440641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2203284694471857127141343914324398853703409749373890255760121419969 : Int) * 915757673879379710339239138861610741284374386218346812849166811150440641 = (2203284694471857127141343914324398853703409749373890255760121419969 : Int) * 915757673879379710339239138861610741284374386218346812849166811150440641 := rfl
  have hBridge19 : (q11EdgeS000G038082P03LogP2 * (q11EdgeS000G038082P03LogY ^ 2)) = q11EdgeS000G038082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P03LogY ^ 2) 2 q11EdgeS000G038082P03LogP2 q11EdgeS000G038082P03LogP3 q11EdgeS000G038082P03LogP2_exact hBridge19
theorem q11EdgeS000G038082P03LogP4_exact : (q11EdgeS000G038082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P03LogP4 := by
  have hBridge1 : q11EdgeS000G038082P03LogP4 = N3.frac (28669986607277622766148200579650886996230284847490960668912280822690450111371089770922241) (889284567172794259731539073670296083022762573542294809278271543233142199485106464138665967960321) := rfl
  have hBridge2 : q11EdgeS000G038082P03LogP3 = N3.frac (2203284694471857127141343914324398853703409749373890255760121419969) (915757673879379710339239138861610741284374386218346812849166811150440641) := rfl
  have hBridge3 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hInt4 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114071837217 : Int) * (-114071837217 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 985439790559 * 985439790559 := rfl
  have hBridge8 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P03LogY ^ 2) = (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) := pow_two q11EdgeS000G038082P03LogY
  have hBridge10 : (q11EdgeS000G038082P03LogY ^ 2) = N3.frac (13012384046061746305089) (971091580816965785532481) := hBridge9.trans hBridge8
  have hInt11 : (915757673879379710339239138861610741284374386218346812849166811150440641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (889284567172794259731539073670296083022762573542294809278271543233142199485106464138665967960321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2203284694471857127141343914324398853703409749373890255760121419969 : Int) * (13012384046061746305089 : Int) * (889284567172794259731539073670296083022762573542294809278271543233142199485106464138665967960321 : Int) = (28669986607277622766148200579650886996230284847490960668912280822690450111371089770922241 : Int) * 915757673879379710339239138861610741284374386218346812849166811150440641 * 971091580816965785532481 := rfl
  have hBridge15 : (q11EdgeS000G038082P03LogP3 * (q11EdgeS000G038082P03LogY ^ 2)) = N3.frac (28669986607277622766148200579650886996230284847490960668912280822690450111371089770922241) (889284567172794259731539073670296083022762573542294809278271543233142199485106464138665967960321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (889284567172794259731539073670296083022762573542294809278271543233142199485106464138665967960321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (889284567172794259731539073670296083022762573542294809278271543233142199485106464138665967960321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (28669986607277622766148200579650886996230284847490960668912280822690450111371089770922241 : Int) * 889284567172794259731539073670296083022762573542294809278271543233142199485106464138665967960321 = (28669986607277622766148200579650886996230284847490960668912280822690450111371089770922241 : Int) * 889284567172794259731539073670296083022762573542294809278271543233142199485106464138665967960321 := rfl
  have hBridge19 : (q11EdgeS000G038082P03LogP3 * (q11EdgeS000G038082P03LogY ^ 2)) = q11EdgeS000G038082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P03LogY ^ 2) 3 q11EdgeS000G038082P03LogP3 q11EdgeS000G038082P03LogP4 q11EdgeS000G038082P03LogP3_exact hBridge19
theorem q11EdgeS000G038082P03LogP5_exact : (q11EdgeS000G038082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P03LogP5 := by
  have hBridge1 : q11EdgeS000G038082P03LogP5 = N3.frac (373064876329343271714983742217298393093875311005105617698462201844281325035220780167165816832056857813681584449) (863576756131959975679864883540031591125721611642202590514480120073133443962595987359933863726466063695689487902464686401) := rfl
  have hBridge2 : q11EdgeS000G038082P03LogP4 = N3.frac (28669986607277622766148200579650886996230284847490960668912280822690450111371089770922241) (889284567172794259731539073670296083022762573542294809278271543233142199485106464138665967960321) := rfl
  have hBridge3 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hInt4 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114071837217 : Int) * (-114071837217 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 985439790559 * 985439790559 := rfl
  have hBridge8 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P03LogY ^ 2) = (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) := pow_two q11EdgeS000G038082P03LogY
  have hBridge10 : (q11EdgeS000G038082P03LogY ^ 2) = N3.frac (13012384046061746305089) (971091580816965785532481) := hBridge9.trans hBridge8
  have hInt11 : (889284567172794259731539073670296083022762573542294809278271543233142199485106464138665967960321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (863576756131959975679864883540031591125721611642202590514480120073133443962595987359933863726466063695689487902464686401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (28669986607277622766148200579650886996230284847490960668912280822690450111371089770922241 : Int) * (13012384046061746305089 : Int) * (863576756131959975679864883540031591125721611642202590514480120073133443962595987359933863726466063695689487902464686401 : Int) = (373064876329343271714983742217298393093875311005105617698462201844281325035220780167165816832056857813681584449 : Int) * 889284567172794259731539073670296083022762573542294809278271543233142199485106464138665967960321 * 971091580816965785532481 := rfl
  have hBridge15 : (q11EdgeS000G038082P03LogP4 * (q11EdgeS000G038082P03LogY ^ 2)) = N3.frac (373064876329343271714983742217298393093875311005105617698462201844281325035220780167165816832056857813681584449) (863576756131959975679864883540031591125721611642202590514480120073133443962595987359933863726466063695689487902464686401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (863576756131959975679864883540031591125721611642202590514480120073133443962595987359933863726466063695689487902464686401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (863576756131959975679864883540031591125721611642202590514480120073133443962595987359933863726466063695689487902464686401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (373064876329343271714983742217298393093875311005105617698462201844281325035220780167165816832056857813681584449 : Int) * 863576756131959975679864883540031591125721611642202590514480120073133443962595987359933863726466063695689487902464686401 = (373064876329343271714983742217298393093875311005105617698462201844281325035220780167165816832056857813681584449 : Int) * 863576756131959975679864883540031591125721611642202590514480120073133443962595987359933863726466063695689487902464686401 := rfl
  have hBridge19 : (q11EdgeS000G038082P03LogP4 * (q11EdgeS000G038082P03LogY ^ 2)) = q11EdgeS000G038082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P03LogY ^ 2) 4 q11EdgeS000G038082P03LogP4 q11EdgeS000G038082P03LogP5 q11EdgeS000G038082P03LogP4_exact hBridge19
theorem q11EdgeS000G038082P03LogP6_exact : (q11EdgeS000G038082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P03LogP6 := by
  have hBridge1 : q11EdgeS000G038082P03LogP6 = N3.frac (4854463444893944808193319190476073085915803913149448439855090804719635135345258961100471603944689338926204764226127577285688871960961) (838612117268972364220660023745189174161396599310876660123752060657956354410661408540336115247644138083408060690536657874581103748164088464490881) := rfl
  have hBridge2 : q11EdgeS000G038082P03LogP5 = N3.frac (373064876329343271714983742217298393093875311005105617698462201844281325035220780167165816832056857813681584449) (863576756131959975679864883540031591125721611642202590514480120073133443962595987359933863726466063695689487902464686401) := rfl
  have hBridge3 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hInt4 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-114071837217 : Int) * (-114071837217 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 985439790559 * 985439790559 := rfl
  have hBridge8 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P03LogY ^ 2) = (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) := pow_two q11EdgeS000G038082P03LogY
  have hBridge10 : (q11EdgeS000G038082P03LogY ^ 2) = N3.frac (13012384046061746305089) (971091580816965785532481) := hBridge9.trans hBridge8
  have hInt11 : (863576756131959975679864883540031591125721611642202590514480120073133443962595987359933863726466063695689487902464686401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (838612117268972364220660023745189174161396599310876660123752060657956354410661408540336115247644138083408060690536657874581103748164088464490881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (373064876329343271714983742217298393093875311005105617698462201844281325035220780167165816832056857813681584449 : Int) * (13012384046061746305089 : Int) * (838612117268972364220660023745189174161396599310876660123752060657956354410661408540336115247644138083408060690536657874581103748164088464490881 : Int) = (4854463444893944808193319190476073085915803913149448439855090804719635135345258961100471603944689338926204764226127577285688871960961 : Int) * 863576756131959975679864883540031591125721611642202590514480120073133443962595987359933863726466063695689487902464686401 * 971091580816965785532481 := rfl
  have hBridge15 : (q11EdgeS000G038082P03LogP5 * (q11EdgeS000G038082P03LogY ^ 2)) = N3.frac (4854463444893944808193319190476073085915803913149448439855090804719635135345258961100471603944689338926204764226127577285688871960961) (838612117268972364220660023745189174161396599310876660123752060657956354410661408540336115247644138083408060690536657874581103748164088464490881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (838612117268972364220660023745189174161396599310876660123752060657956354410661408540336115247644138083408060690536657874581103748164088464490881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (838612117268972364220660023745189174161396599310876660123752060657956354410661408540336115247644138083408060690536657874581103748164088464490881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4854463444893944808193319190476073085915803913149448439855090804719635135345258961100471603944689338926204764226127577285688871960961 : Int) * 838612117268972364220660023745189174161396599310876660123752060657956354410661408540336115247644138083408060690536657874581103748164088464490881 = (4854463444893944808193319190476073085915803913149448439855090804719635135345258961100471603944689338926204764226127577285688871960961 : Int) * 838612117268972364220660023745189174161396599310876660123752060657956354410661408540336115247644138083408060690536657874581103748164088464490881 := rfl
  have hBridge19 : (q11EdgeS000G038082P03LogP5 * (q11EdgeS000G038082P03LogY ^ 2)) = q11EdgeS000G038082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P03LogY ^ 2) 5 q11EdgeS000G038082P03LogP5 q11EdgeS000G038082P03LogP6 q11EdgeS000G038082P03LogP5_exact hBridge19
def q11EdgeS000G038082P03LogPositive : QI := ⟨((1268547590619 : Rat) / 1099511627776), ((39642112207 : Rat) / 34359738368)⟩
theorem q11EdgeS000G038082P03LogPositive_exact : logPos q11EdgeS000G038082P03LogArgument q11EdgeS000G038082P03LogK = q11EdgeS000G038082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G038082P03LogArgument q11EdgeS000G038082P03LogK q11EdgeS000G038082P03LogDown q11EdgeS000G038082P03LogUp q11EdgeS000G038082P03LogY q11EdgeS000G038082P03LogH0 q11EdgeS000G038082P03LogP6 q11EdgeS000G038082P03LogPositive
    q11EdgeS000G038082P03LogDown_exact q11EdgeS000G038082P03LogUp_exact q11EdgeS000G038082P03LogY_exact q11EdgeS000G038082P03LogH0_exact q11EdgeS000G038082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P03LogDown = N3.frac (435683976671) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G038082P03LogUp = N3.frac (871367953343) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082P03LogY = N3.frac (-114071837217) (985439790559) := rfl
  have hBridge7 : q11EdgeS000G038082P03LogH0 = N3.frac (47710591781976450794289224424704204742909735958875379980176870720303446709528161105819997487265725389756300089476878804116) (47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055) := rfl
  have hBridge8 : q11EdgeS000G038082P03LogP6 = N3.frac (4854463444893944808193319190476073085915803913149448439855090804719635135345258961100471603944689338926204764226127577285688871960961) (838612117268972364220660023745189174161396599310876660123752060657956354410661408540336115247644138083408060690536657874581103748164088464490881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (435683976671 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 435683976670 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G038082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (985439790559 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 985439790558 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-114071837217 : Int) * 1 < (0 : Int) * 985439790559 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 114071837216 rfl
  have hBridge16 : q11EdgeS000G038082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G038082P03LogY) = N3.frac (114071837217) (985439790559) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-114071837217) (985439790559))
  have hInt18 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46805159373186459157007523145800921170814604540793763126312009126990078602974742404764887091028520079042577135833652063279228051848745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-114071837217 : Int) * (47710591781976450794289224424704204742909735958875379980176870720303446709528161105819997487265725389756300089476878804116 : Int) * (46805159373186459157007523145800921170814604540793763126312009126990078602974742404764887091028520079042577135833652063279228051848745 : Int) = (-5442434859280355649533570761792038516808638735225283751487756683674908309893330676540449464670724857083704543107009053628357981585172 : Int) * 985439790559 * 47496721587257798662392568594701737511914688640321142478296406604022339417942779304796362504955633503262921834635557752055 := rfl
  have hBridge22 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogH0) = N3.frac (-5442434859280355649533570761792038516808638735225283751487756683674908309893330676540449464670724857083704543107009053628357981585172) (46805159373186459157007523145800921170814604540793763126312009126990078602974742404764887091028520079042577135833652063279228051848745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (46805159373186459157007523145800921170814604540793763126312009126990078602974742404764887091028520079042577135833652063279228051848745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46805159373186459157007523145800921170814604540793763126312009126990078602974742404764887091028520079042577135833652063279228051848745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5442434859280355649533570761792038516808638735225283751487756683674908309893330676540449464670724857083704543107009053628357981585172 : Int) * (46805159373186459157007523145800921170814604540793763126312009126990078602974742404764887091028520079042577135833652063279228051848745 : Int) = (-10884869718560711299067141523584077033617277470450567502975513367349816619786661353080898929341449714167409086214018107256715963170344 : Int) * 1 * 46805159373186459157007523145800921170814604540793763126312009126990078602974742404764887091028520079042577135833652063279228051848745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogH0)) = N3.frac (-10884869718560711299067141523584077033617277470450567502975513367349816619786661353080898929341449714167409086214018107256715963170344) (46805159373186459157007523145800921170814604540793763126312009126990078602974742404764887091028520079042577135833652063279228051848745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (838612117268972364220660023745189174161396599310876660123752060657956354410661408540336115247644138083408060690536657874581103748164088464490881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (826401749201775673666766279060203186569440839287845139683031657676021173627405354308652755313102125851077714999814805049239040967449869217213041681205392479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (114071837217 : Int) * (4854463444893944808193319190476073085915803913149448439855090804719635135345258961100471603944689338926204764226127577285688871960961 : Int) * (826401749201775673666766279060203186569440839287845139683031657676021173627405354308652755313102125851077714999814805049239040967449869217213041681205392479 : Int) = (553757563861819121989210594562908825789982439348475488224484533344731754482738143303363531987109497341625371440412689974407687706039098770885537 : Int) * 985439790559 * 838612117268972364220660023745189174161396599310876660123752060657956354410661408540336115247644138083408060690536657874581103748164088464490881 := rfl
  have hBridge32 : ((-q11EdgeS000G038082P03LogY) * q11EdgeS000G038082P03LogP6) = N3.frac (553757563861819121989210594562908825789982439348475488224484533344731754482738143303363531987109497341625371440412689974407687706039098770885537) (826401749201775673666766279060203186569440839287845139683031657676021173627405354308652755313102125851077714999814805049239040967449869217213041681205392479) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (985439790559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-114071837217 : Int) * (-114071837217 : Int) * (971091580816965785532481 : Int) = (13012384046061746305089 : Int) * 985439790559 * 985439790559 := rfl
  have hBridge37 : (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) = N3.frac (13012384046061746305089) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G038082P03LogY ^ 2) = (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogY) := pow_two q11EdgeS000G038082P03LogY
  have hBridge39 : (q11EdgeS000G038082P03LogY ^ 2) = N3.frac (13012384046061746305089) (971091580816965785532481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 971091580816965785532481 - (13012384046061746305089 : Int) * 1) * (971091580816965785532481 : Int) = (958079196770904039227392 : Int) * 1 * 971091580816965785532481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G038082P03LogY ^ 2)) = N3.frac (958079196770904039227392) (971091580816965785532481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (826401749201775673666766279060203186569440839287845139683031657676021173627405354308652755313102125851077714999814805049239040967449869217213041681205392479 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (971091580816965785532481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (815328172672666057540070436471156134518320103766785243735108781188267032780630914524172434212888004711929322738130315696857593512545785875536530231764451328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (958079196770904039227392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (553757563861819121989210594562908825789982439348475488224484533344731754482738143303363531987109497341625371440412689974407687706039098770885537 : Int) * 971091580816965785532481 * (815328172672666057540070436471156134518320103766785243735108781188267032780630914524172434212888004711929322738130315696857593512545785875536530231764451328 : Int) = (553757563861819121989210594562908825789982439348475488224484533344731754482738143303363531987109497341625371440412689974407687706039098770885537 : Int) * 826401749201775673666766279060203186569440839287845139683031657676021173627405354308652755313102125851077714999814805049239040967449869217213041681205392479 * (958079196770904039227392 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G038082P03LogY) * q11EdgeS000G038082P03LogP6) / ((1 : Rat) - (q11EdgeS000G038082P03LogY ^ 2))) = N3.frac (553757563861819121989210594562908825789982439348475488224484533344731754482738143303363531987109497341625371440412689974407687706039098770885537) (815328172672666057540070436471156134518320103766785243735108781188267032780630914524172434212888004711929322738130315696857593512545785875536530231764451328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (815328172672666057540070436471156134518320103766785243735108781188267032780630914524172434212888004711929322738130315696857593512545785875536530231764451328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (407664086336333028770035218235578067259160051883392621867554390594133516390315457262086217106444002355964661369065157848428796756272892937768265115882225664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (553757563861819121989210594562908825789982439348475488224484533344731754482738143303363531987109497341625371440412689974407687706039098770885537 : Int) * (407664086336333028770035218235578067259160051883392621867554390594133516390315457262086217106444002355964661369065157848428796756272892937768265115882225664 : Int) = (553757563861819121989210594562908825789982439348475488224484533344731754482738143303363531987109497341625371440412689974407687706039098770885537 : Int) * 1 * 815328172672666057540070436471156134518320103766785243735108781188267032780630914524172434212888004711929322738130315696857593512545785875536530231764451328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G038082P03LogY) * q11EdgeS000G038082P03LogP6) / ((1 : Rat) - (q11EdgeS000G038082P03LogY ^ 2)))) = N3.frac (553757563861819121989210594562908825789982439348475488224484533344731754482738143303363531987109497341625371440412689974407687706039098770885537) (407664086336333028770035218235578067259160051883392621867554390594133516390315457262086217106444002355964661369065157848428796756272892937768265115882225664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS000G038082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS000G038082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS000G038082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G038082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((871367953343 : Int) * 549755813888 - (435683976671 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G038082P03LogUp - q11EdgeS000G038082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (871367953342 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (435683976671 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (871367953342 : Int) = (1 : Int) * 1099511627776 * (435683976671 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G038082P03LogUp - q11EdgeS000G038082P03LogDown) / q11EdgeS000G038082P03LogDown) = N3.frac (1) (871367953342) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (46805159373186459157007523145800921170814604540793763126312009126990078602974742404764887091028520079042577135833652063279228051848745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (407664086336333028770035218235578067259160051883392621867554390594133516390315457262086217106444002355964661369065157848428796756272892937768265115882225664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10884869718560711299067141523584077033617277470450567502975513367349816619786661353080898929341449714167409086214018107256715963170344 : Int) * 407664086336333028770035218235578067259160051883392621867554390594133516390315457262086217106444002355964661369065157848428796756272892937768265115882225664 - (553757563861819121989210594562908825789982439348475488224484533344731754482738143303363531987109497341625371440412689974407687706039098770885537 : Int) * 46805159373186459157007523145800921170814604540793763126312009126990078602974742404764887091028520079042577135833652063279228051848745) * (22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520 : Int) = (-5214283618487747961562770253279607162302540164034309983152592677414560737562817493704197510582942758461197057769231031560021427863754593770100445890722135959 : Int) * 46805159373186459157007523145800921170814604540793763126312009126990078602974742404764887091028520079042577135833652063279228051848745 * 407664086336333028770035218235578067259160051883392621867554390594133516390315457262086217106444002355964661369065157848428796756272892937768265115882225664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P03LogY) * q11EdgeS000G038082P03LogP6) / ((1 : Rat) - (q11EdgeS000G038082P03LogY ^ 2))))) = N3.frac (-5214283618487747961562770253279607162302540164034309983152592677414560737562817493704197510582942758461197057769231031560021427863754593770100445890722135959) (22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G038082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2138283228730994852290338230415038461614017758711490078231381557719930973192915930692171281896059048612409245996340149084432966384411727102017839562752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-5214283618487747961562770253279607162302540164034309983152592677414560737562817493704197510582942758461197057769231031560021427863754593770100445890722135959 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520) * (2138283228730994852290338230415038461614017758711490078231381557719930973192915930692171281896059048612409245996340149084432966384411727102017839562752000000000000000000000 : Int) = (2467017145926050378021604682789998428352013580710077733365203469060379669136864856299878483329127422648353811329520689369040496080648201592094773430030176486771645578336793 : Int) * 22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P03LogY) * q11EdgeS000G038082P03LogP6) / ((1 : Rat) - (q11EdgeS000G038082P03LogY ^ 2))))) + ((q11EdgeS000G038082P03LogK : Rat) * L2.lo)) = N3.frac (2467017145926050378021604682789998428352013580710077733365203469060379669136864856299878483329127422648353811329520689369040496080648201592094773430030176486771645578336793) (2138283228730994852290338230415038461614017758711490078231381557719930973192915930692171281896059048612409245996340149084432966384411727102017839562752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (46805159373186459157007523145800921170814604540793763126312009126990078602974742404764887091028520079042577135833652063279228051848745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (407664086336333028770035218235578067259160051883392621867554390594133516390315457262086217106444002355964661369065157848428796756272892937768265115882225664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10884869718560711299067141523584077033617277470450567502975513367349816619786661353080898929341449714167409086214018107256715963170344 : Int) * 407664086336333028770035218235578067259160051883392621867554390594133516390315457262086217106444002355964661369065157848428796756272892937768265115882225664 + (553757563861819121989210594562908825789982439348475488224484533344731754482738143303363531987109497341625371440412689974407687706039098770885537 : Int) * 46805159373186459157007523145800921170814604540793763126312009126990078602974742404764887091028520079042577135833652063279228051848745) * (22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520 : Int) = (-5214283618426834629537970149860793996900620193197411914824260373709867438894897000711096314819572769942615013061652240701576031966569748122436145025924726889 : Int) * 46805159373186459157007523145800921170814604540793763126312009126990078602974742404764887091028520079042577135833652063279228051848745 * 407664086336333028770035218235578067259160051883392621867554390594133516390315457262086217106444002355964661369065157848428796756272892937768265115882225664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P03LogY) * q11EdgeS000G038082P03LogP6) / ((1 : Rat) - (q11EdgeS000G038082P03LogY ^ 2))))) = N3.frac (-5214283618426834629537970149860793996900620193197411914824260373709867438894897000711096314819572769942615013061652240701576031966569748122436145025924726889) (22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (871367953342 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5214283618426834629537970149860793996900620193197411914824260373709867438894897000711096314819572769942615013061652240701576031966569748122436145025924726889 : Int) * 871367953342 + (1 : Int) * 22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520) * (22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520 : Int) = (-5214283618401103221052606476082952455635061409689530602032979437964807496969460085701016841290934103110602204262578038616460782647142265626587677555378356329 : Int) * 22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520 * 871367953342 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P03LogY) * q11EdgeS000G038082P03LogP6) / ((1 : Rat) - (q11EdgeS000G038082P03LogY ^ 2))))) + ((q11EdgeS000G038082P03LogUp - q11EdgeS000G038082P03LogDown) / q11EdgeS000G038082P03LogDown)) = N3.frac (-5214283618401103221052606476082952455635061409689530602032979437964807496969460085701016841290934103110602204262578038616460782647142265626587677555378356329) (22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G038082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2138283228730994852290338230415038461614017758711490078231381557719930973192915930692171281896059048612409245996340149084432966384411727102017839562752000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5214283618401103221052606476082952455635061409689530602032979437964807496969460085701016841290934103110602204262578038616460782647142265626587677555378356329 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520) * (2138283228730994852290338230415038461614017758711490078231381557719930973192915930692171281896059048612409245996340149084432966384411727102017839562752000000000000000000000 : Int) = (2467017145934313464393503984957285428992137198678703085129703213967465700955139200836520115036790325065481834228038472839453394904120176490131724111576749920948520612931047 : Int) * 22421524748498316582351937002956793699253802853586594202715491482677343401467350149414741940854420129578056375298583681663583821595009111577254581373522411520 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P03LogY) * q11EdgeS000G038082P03LogP6) / ((1 : Rat) - (q11EdgeS000G038082P03LogY ^ 2))))) + ((q11EdgeS000G038082P03LogUp - q11EdgeS000G038082P03LogDown) / q11EdgeS000G038082P03LogDown)) + ((q11EdgeS000G038082P03LogK : Rat) * L2.hi)) = N3.frac (2467017145934313464393503984957285428992137198678703085129703213967465700955139200836520115036790325065481834228038472839453394904120176490131724111576749920948520612931047) (2138283228730994852290338230415038461614017758711490078231381557719930973192915930692171281896059048612409245996340149084432966384411727102017839562752000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2138283228730994852290338230415038461614017758711490078231381557719930973192915930692171281896059048612409245996340149084432966384411727102017839562752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1268547590619 : Int) * 2138283228730994852290338230415038461614017758711490078231381557719930973192915930692171281896059048612409245996340149084432966384411727102017839562752000000000000000000000 ≤ (2467017145926050378021604682789998428352013580710077733365203469060379669136864856299878483329127422648353811329520689369040496080648201592094773430030176486771645578336793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 733781301314343224434200265125615484056685848124476702730588002385205721031846981296611921185883748239115676990675918135536130777845517229648132747364961039240194181562368 rfl
  have hInt115 : (2467017145926050378021604682789998428352013580710077733365203469060379669136864856299878483329127422648353811329520689369040496080648201592094773430030176486771645578336793 : Int) * 1099511627776 < ((1268547590619 : Int)+1) * 2138283228730994852290338230415038461614017758711490078231381557719930973192915930692171281896059048612409245996340149084432966384411727102017839562752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1404501927416651627856137965289422977557331910587013375500793555334725252161068949395559360710175300373293569005664230948896835606566209872369706815387038960759805818437631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P03LogY) * q11EdgeS000G038082P03LogP6) / ((1 : Rat) - (q11EdgeS000G038082P03LogY ^ 2))))) + ((q11EdgeS000G038082P03LogK : Rat) * L2.lo))) = N3.frac (1268547590619) 1099511627776 := root129_rdn_cert (1268547590619 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2138283228730994852290338230415038461614017758711490078231381557719930973192915930692171281896059048612409245996340149084432966384411727102017839562752000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1268547590624 : Int)-1) * 2138283228730994852290338230415038461614017758711490078231381557719930973192915930692171281896059048612409245996340149084432966384411727102017839562752000000000000000000000 < (2467017145934313464393503984957285428992137198678703085129703213967465700955139200836520115036790325065481834228038472839453394904120176490131724111576749920948520612931047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1266007933611047645985062075052534808146237828964224722931990492888835413082476213789059202946724953923368454242508042020270661298217879684282336263291221022904721417961471 rfl
  have hInt119 : (2467017145934313464393503984957285428992137198678703085129703213967465700955139200836520115036790325065481834228038472839453394904120176490131724111576749920948520612931047 : Int) * 1099511627776 ≤ (1268547590624 : Int) * 2138283228730994852290338230415038461614017758711490078231381557719930973192915930692171281896059048612409245996340149084432966384411727102017839562752000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 872275295119947206305276155362503653467779929747265355299391064831095560110439716903112078949334094689040791753832107064162305086193847417735503299460778977095278582038528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P03LogY) * q11EdgeS000G038082P03LogP6) / ((1 : Rat) - (q11EdgeS000G038082P03LogY ^ 2))))) + ((q11EdgeS000G038082P03LogUp - q11EdgeS000G038082P03LogDown) / q11EdgeS000G038082P03LogDown)) + ((q11EdgeS000G038082P03LogK : Rat) * L2.hi))) = N3.frac (1268547590624) 1099511627776 := root129_rup_cert (1268547590624 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G038082P03LogPositive.lo = N3.frac (1268547590619) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G038082P03LogPositive.hi = N3.frac (39642112207) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1268547590619 : Int) * 1099511627776 = (1268547590619 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS000G038082P03LogY) * q11EdgeS000G038082P03LogP6) / ((1 : Rat) - (q11EdgeS000G038082P03LogY ^ 2))))) + ((q11EdgeS000G038082P03LogK : Rat) * L2.lo))) = q11EdgeS000G038082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1268547590624 : Int) * 34359738368 = (39642112207 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G038082P03LogY * q11EdgeS000G038082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS000G038082P03LogY) * q11EdgeS000G038082P03LogP6) / ((1 : Rat) - (q11EdgeS000G038082P03LogY ^ 2))))) + ((q11EdgeS000G038082P03LogUp - q11EdgeS000G038082P03LogDown) / q11EdgeS000G038082P03LogDown)) + ((q11EdgeS000G038082P03LogK : Rat) * L2.hi))) = q11EdgeS000G038082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G038082P03LogValue : QI := ⟨((1268547590619 : Rat) / 1099511627776), ((39642112207 : Rat) / 34359738368)⟩
theorem q11EdgeS000G038082P03LogValue_exact : logI q11EdgeS000G038082P03LogArgument = q11EdgeS000G038082P03LogValue := by
  refine q11LogI082_exact q11EdgeS000G038082P03LogArgument q11EdgeS000G038082P03LogK q11EdgeS000G038082P03LogPositive q11EdgeS000G038082P03LogValue q11EdgeS000G038082P03LogK_exact q11EdgeS000G038082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P03LogArgument = N3.frac (19382031825187122707610030238489446505441) (6114170621023723712872914455927626562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6114170621023723712872914455927626562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6114170621023723712872914455927626562499 rfl
  have hInt7 : (0 : Int) * 6114170621023723712872914455927626562500 < (19382031825187122707610030238489446505441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19382031825187122707610030238489446505440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G038082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P03LogPositive.lo = N3.frac (1268547590619) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G038082P03LogPositive.hi = N3.frac (39642112207) (34359738368) := rfl
  have hBridge11 : q11EdgeS000G038082P03LogValue.lo = N3.frac (1268547590619) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G038082P03LogValue.hi = N3.frac (39642112207) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1268547590619 : Int) * 1099511627776 = (1268547590619 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G038082P03LogPositive.lo = q11EdgeS000G038082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39642112207 : Int) * 34359738368 = (39642112207 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS000G038082P03LogPositive.hi = q11EdgeS000G038082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G038082P03AtanMagnitude : Rat := ((139119035631885296271 : Rat) / 5284482003125000000)
def q11EdgeS000G038082P03AtanReduced : Rat := ((5284482003125000000 : Rat) / 139119035631885296271)
def q11EdgeS000G038082P03AtanRatio : Rat := ((5284482003125000000 : Rat) / 139119035631885296271)
def q11EdgeS000G038082P03AtanDown : Rat := ((10441327067 : Rat) / 274877906944)
def q11EdgeS000G038082P03AtanUp : Rat := ((41765308269 : Rat) / 1099511627776)
def q11EdgeS000G038082P03AtanIndex : Nat := 0
theorem q11EdgeS000G038082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G038082P03AtanArgument = q11EdgeS000G038082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS000G038082P03AtanArgument = N3.frac (139119035631885296271) (5284482003125000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5284482003125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5284482003124999999 rfl
  have hInt5 : (0 : Int) * 5284482003125000000 ≤ (139119035631885296271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139119035631885296271 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G038082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G038082P03AtanMagnitude = N3.frac (139119035631885296271) (5284482003125000000) := rfl
  have hInt8 : (5284482003125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5284482003125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139119035631885296271 : Int) * 5284482003125000000 = (139119035631885296271 : Int) * 5284482003125000000 := rfl
  have hBridge11 : q11EdgeS000G038082P03AtanArgument = q11EdgeS000G038082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G038082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS000G038082P03AtanMagnitude = q11EdgeS000G038082P03AtanReduced := by
  have hBridge1 : q11EdgeS000G038082P03AtanMagnitude = N3.frac (139119035631885296271) (5284482003125000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5284482003125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5284482003124999999 rfl
  have hInt5 : (1 : Int) * 5284482003125000000 < (139119035631885296271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133834553628760296270 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G038082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5284482003125000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (139119035631885296271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (139119035631885296271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5284482003125000000 * (139119035631885296271 : Int) = (5284482003125000000 : Int) * 1 * (139119035631885296271 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G038082P03AtanMagnitude) = N3.frac (5284482003125000000) (139119035631885296271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G038082P03AtanReduced = N3.frac (5284482003125000000) (139119035631885296271) := rfl
  have hInt14 : (139119035631885296271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (139119035631885296271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5284482003125000000 : Int) * 139119035631885296271 = (5284482003125000000 : Int) * 139119035631885296271 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G038082P03AtanMagnitude) = q11EdgeS000G038082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G038082P03AtanIndex_exact : atIdx q11EdgeS000G038082P03AtanReduced = q11EdgeS000G038082P03AtanIndex := by
  have hBridge1 : q11EdgeS000G038082P03AtanReduced = N3.frac (5284482003125000000) (139119035631885296271) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (139119035631885296271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 139119035631885296270 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5284482003125000000 : Int) * 8 < (1 : Int) * 139119035631885296271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96843179606885296270 rfl
  have hBridge13 : q11EdgeS000G038082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G038082P03AtanIndex]
theorem q11EdgeS000G038082P03AtanRatio_exact : (q11EdgeS000G038082P03AtanReduced - (q11EdgeS000G038082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS000G038082P03AtanReduced * ((q11EdgeS000G038082P03AtanIndex : Rat) / 4)) = q11EdgeS000G038082P03AtanRatio := by
  have hBridge1 : q11EdgeS000G038082P03AtanReduced = N3.frac (5284482003125000000) (139119035631885296271) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G038082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G038082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G038082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G038082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (139119035631885296271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (139119035631885296271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5284482003125000000 : Int) * 1 - (0 : Int) * 139119035631885296271) * (139119035631885296271 : Int) = (5284482003125000000 : Int) * 139119035631885296271 * 1 := rfl
  have hBridge16 : (q11EdgeS000G038082P03AtanReduced - ((q11EdgeS000G038082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5284482003125000000) (139119035631885296271) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (139119035631885296271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5284482003125000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 139119035631885296271 * 1 := rfl
  have hBridge22 : (q11EdgeS000G038082P03AtanReduced * ((q11EdgeS000G038082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G038082P03AtanReduced * ((q11EdgeS000G038082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (139119035631885296271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (139119035631885296271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5284482003125000000 : Int) * 1 * (139119035631885296271 : Int) = (5284482003125000000 : Int) * 139119035631885296271 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P03AtanReduced - ((q11EdgeS000G038082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P03AtanReduced * ((q11EdgeS000G038082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5284482003125000000) (139119035631885296271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G038082P03AtanRatio = N3.frac (5284482003125000000) (139119035631885296271) := rfl
  have hInt35 : (139119035631885296271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (139119035631885296271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5284482003125000000 : Int) * 139119035631885296271 = (5284482003125000000 : Int) * 139119035631885296271 := rfl
  have hBridge38 : ((q11EdgeS000G038082P03AtanReduced - ((q11EdgeS000G038082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G038082P03AtanReduced * ((q11EdgeS000G038082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G038082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G038082P03AtanDown_exact : rdn q11EdgeS000G038082P03AtanRatio = q11EdgeS000G038082P03AtanDown := by
  have hBridge1 : q11EdgeS000G038082P03AtanRatio = N3.frac (5284482003125000000) (139119035631885296271) := rfl
  have hInt2 : 0 < (139119035631885296271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (41765308268 : Int) * 139119035631885296271 ≤ (5284482003125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96380300025174131372 rfl
  have hInt4 : (5284482003125000000 : Int) * 1099511627776 < ((41765308268 : Int)+1) * 139119035631885296271 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42738735606711164898 rfl
  have hBridge5 : (rdn q11EdgeS000G038082P03AtanRatio) = N3.frac (41765308268) 1099511627776 := root129_rdn_cert (41765308268 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41765308268 : Int) * 274877906944 = (10441327067 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G038082P03AtanRatio) = q11EdgeS000G038082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G038082P03AtanUp_exact : rup q11EdgeS000G038082P03AtanRatio = q11EdgeS000G038082P03AtanUp := by
  have hBridge1 : q11EdgeS000G038082P03AtanRatio = N3.frac (5284482003125000000) (139119035631885296271) := rfl
  have hInt2 : 0 < (139119035631885296271 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((41765308269 : Int)-1) * 139119035631885296271 < (5284482003125000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96380300025174131371 rfl
  have hInt4 : (5284482003125000000 : Int) * 1099511627776 ≤ (41765308269 : Int) * 139119035631885296271 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42738735606711164899 rfl
  have hBridge5 : (rup q11EdgeS000G038082P03AtanRatio) = N3.frac (41765308269) 1099511627776 := root129_rup_cert (41765308269 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G038082P03AtanUp = N3.frac (41765308269) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (41765308269 : Int) * 1099511627776 = (41765308269 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G038082P03AtanRatio) = q11EdgeS000G038082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G038082P03AtanH0 : Rat := ((8528896471702447146725932789500604758452713040694844896320553917023328819167893572062712986235640495094039522440269533 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G038082P03AtanH1 : Rat := ((37611868446882773592145601724561940994043929847073834446886785523994752737662076840198203001563 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G038082P03AtanH2 : Rat := ((298624145167354104740194746876231339998962040728953371569969670986235053 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G038082P03AtanH3 : Rat := ((564556553971036542187504951282474080525198723919 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G038082P03AtanH4 : Rat := ((830155309186776956208095 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G038082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G038082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G038082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G038082P03AtanP1 : Rat := ((109021310920066822489 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G038082P03AtanP2 : Rat := ((11885646234729881397099439025005036155121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G038082P03AtanP3 : Rat := ((1295788733642407930472680057020284683129442460974740175316169 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G038082P03AtanP4 : Rat := ((141268586417148606913935938795959308614279382490192400573783987356908402774524641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G038082P03AtanP5 : Rat := ((15401286483022287012770977126633242032322484574353194842855068160850085263025574692480787962303451449 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G038082P03AtanP6 : Rat := ((1679068442234595206005380313535556623892005981910202719728165312506331256489593813513768959136484795646875877879112836561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G038082P03AtanH6_exact : hsum (-q11EdgeS000G038082P03AtanDown ^ 2) 6 0 = q11EdgeS000G038082P03AtanH6 := by
  have hBridge1 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10441327067 : Int) * (10441327067 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (109021310920066822489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03AtanDown ^ 2) = (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) := pow_two q11EdgeS000G038082P03AtanDown
  have hBridge8 : (q11EdgeS000G038082P03AtanDown ^ 2) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P03AtanDown ^ 2)) = N3.frac (-109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G038082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G038082P03AtanH5_exact : hsum (-q11EdgeS000G038082P03AtanDown ^ 2) 5 1 = q11EdgeS000G038082P03AtanH5 := by
  have hBridge1 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10441327067 : Int) * (10441327067 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (109021310920066822489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03AtanDown ^ 2) = (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) := pow_two q11EdgeS000G038082P03AtanDown
  have hBridge8 : (q11EdgeS000G038082P03AtanDown ^ 2) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P03AtanDown ^ 2)) = N3.frac (-109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-109021310920066822489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH6)) = q11EdgeS000G038082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P03AtanDown ^ 2) 5 0 q11EdgeS000G038082P03AtanH6 q11EdgeS000G038082P03AtanH5 q11EdgeS000G038082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eac231aca0f54350 : q11EdgeS000G038082P03AtanH4 = N3.frac (830155309186776956208095) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P03AtanH4_exact : hsum (-q11EdgeS000G038082P03AtanDown ^ 2) 4 2 = q11EdgeS000G038082P03AtanH4 := by
  have hBridge1 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10441327067 : Int) * (10441327067 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (109021310920066822489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03AtanDown ^ 2) = (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) := pow_two q11EdgeS000G038082P03AtanDown
  have hBridge8 : (q11EdgeS000G038082P03AtanDown ^ 2) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P03AtanDown ^ 2)) = N3.frac (-109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P03AtanH4 = N3.frac (830155309186776956208095) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eac231aca0f54350
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-109021310920066822489 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-109021310920066822489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH5) = N3.frac (-109021310920066822489) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-109021310920066822489 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830155309186776956208095 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH5)) = N3.frac (830155309186776956208095) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830155309186776956208095 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830155309186776956208095 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH5)) = q11EdgeS000G038082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P03AtanDown ^ 2) 4 1 q11EdgeS000G038082P03AtanH5 q11EdgeS000G038082P03AtanH4 q11EdgeS000G038082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1cbe2b9b76f9e806 : q11EdgeS000G038082P03AtanH3 = N3.frac (564556553971036542187504951282474080525198723919) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P03AtanH3_exact : hsum (-q11EdgeS000G038082P03AtanDown ^ 2) 3 3 = q11EdgeS000G038082P03AtanH3 := by
  have hBridge1 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10441327067 : Int) * (10441327067 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (109021310920066822489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03AtanDown ^ 2) = (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) := pow_two q11EdgeS000G038082P03AtanDown
  have hBridge8 : (q11EdgeS000G038082P03AtanDown ^ 2) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P03AtanDown ^ 2)) = N3.frac (-109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P03AtanH3 = N3.frac (564556553971036542187504951282474080525198723919) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1cbe2b9b76f9e806
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P03AtanH4 = N3.frac (830155309186776956208095) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_eac231aca0f54350
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-109021310920066822489 : Int) * (830155309186776956208095 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-90504620074795815939470374217999068909848455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH4) = N3.frac (-90504620074795815939470374217999068909848455) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-90504620074795815939470374217999068909848455 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564556553971036542187504951282474080525198723919 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH4)) = N3.frac (564556553971036542187504951282474080525198723919) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564556553971036542187504951282474080525198723919 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564556553971036542187504951282474080525198723919 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH4)) = q11EdgeS000G038082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P03AtanDown ^ 2) 3 2 q11EdgeS000G038082P03AtanH4 q11EdgeS000G038082P03AtanH3 q11EdgeS000G038082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_03ef3ac73cb6bbd7 : q11EdgeS000G038082P03AtanH2 = N3.frac (298624145167354104740194746876231339998962040728953371569969670986235053) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P03AtanH2_exact : hsum (-q11EdgeS000G038082P03AtanDown ^ 2) 2 4 = q11EdgeS000G038082P03AtanH2 := by
  have hBridge1 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10441327067 : Int) * (10441327067 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (109021310920066822489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03AtanDown ^ 2) = (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) := pow_two q11EdgeS000G038082P03AtanDown
  have hBridge8 : (q11EdgeS000G038082P03AtanDown ^ 2) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P03AtanDown ^ 2)) = N3.frac (-109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P03AtanH2 = N3.frac (298624145167354104740194746876231339998962040728953371569969670986235053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_03ef3ac73cb6bbd7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P03AtanH3 = N3.frac (564556553971036542187504951282474080525198723919) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1cbe2b9b76f9e806
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-109021310920066822489 : Int) * (564556553971036542187504951282474080525198723919 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-61548695602437860614623281728464982065323325635299220101431891414391 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH3) = N3.frac (-61548695602437860614623281728464982065323325635299220101431891414391) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-61548695602437860614623281728464982065323325635299220101431891414391 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298624145167354104740194746876231339998962040728953371569969670986235053 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH3)) = N3.frac (298624145167354104740194746876231339998962040728953371569969670986235053) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298624145167354104740194746876231339998962040728953371569969670986235053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298624145167354104740194746876231339998962040728953371569969670986235053 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH3)) = q11EdgeS000G038082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P03AtanDown ^ 2) 2 3 q11EdgeS000G038082P03AtanH3 q11EdgeS000G038082P03AtanH2 q11EdgeS000G038082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7bc9e42551628b43 : q11EdgeS000G038082P03AtanH1 = N3.frac (37611868446882773592145601724561940994043929847073834446886785523994752737662076840198203001563) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P03AtanH1_exact : hsum (-q11EdgeS000G038082P03AtanDown ^ 2) 1 5 = q11EdgeS000G038082P03AtanH1 := by
  have hBridge1 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10441327067 : Int) * (10441327067 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (109021310920066822489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03AtanDown ^ 2) = (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) := pow_two q11EdgeS000G038082P03AtanDown
  have hBridge8 : (q11EdgeS000G038082P03AtanDown ^ 2) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P03AtanDown ^ 2)) = N3.frac (-109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P03AtanH1 = N3.frac (37611868446882773592145601724561940994043929847073834446886785523994752737662076840198203001563) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7bc9e42551628b43
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P03AtanH2 = N3.frac (298624145167354104740194746876231339998962040728953371569969670986235053) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_03ef3ac73cb6bbd7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-109021310920066822489 : Int) * (298624145167354104740194746876231339998962040728953371569969670986235053 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-32556395778529282095274597243367422187206067872667464869089980074213681964385490070980506917 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH2) = N3.frac (-32556395778529282095274597243367422187206067872667464869089980074213681964385490070980506917) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-32556395778529282095274597243367422187206067872667464869089980074213681964385490070980506917 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37611868446882773592145601724561940994043929847073834446886785523994752737662076840198203001563 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH2)) = N3.frac (37611868446882773592145601724561940994043929847073834446886785523994752737662076840198203001563) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37611868446882773592145601724561940994043929847073834446886785523994752737662076840198203001563 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37611868446882773592145601724561940994043929847073834446886785523994752737662076840198203001563 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH2)) = q11EdgeS000G038082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P03AtanDown ^ 2) 1 4 q11EdgeS000G038082P03AtanH2 q11EdgeS000G038082P03AtanH1 q11EdgeS000G038082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0f5213e246652abb : q11EdgeS000G038082P03AtanH0 = N3.frac (8528896471702447146725932789500604758452713040694844896320553917023328819167893572062712986235640495094039522440269533) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P03AtanH0_exact : hsum (-q11EdgeS000G038082P03AtanDown ^ 2) 0 6 = q11EdgeS000G038082P03AtanH0 := by
  have hBridge1 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10441327067 : Int) * (10441327067 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (109021310920066822489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G038082P03AtanDown ^ 2) = (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) := pow_two q11EdgeS000G038082P03AtanDown
  have hBridge8 : (q11EdgeS000G038082P03AtanDown ^ 2) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G038082P03AtanDown ^ 2)) = N3.frac (-109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G038082P03AtanH0 = N3.frac (8528896471702447146725932789500604758452713040694844896320553917023328819167893572062712986235640495094039522440269533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0f5213e246652abb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G038082P03AtanH1 = N3.frac (37611868446882773592145601724561940994043929847073834446886785523994752737662076840198203001563) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7bc9e42551628b43
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-109021310920066822489 : Int) * (37611868446882773592145601724561940994043929847073834446886785523994752737662076840198203001563 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-4100495204232257683246832186746606209867995065328397706998373333635301971971100971689049587874048368145851710550307 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH1) = N3.frac (-4100495204232257683246832186746606209867995065328397706998373333635301971971100971689049587874048368145851710550307) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-4100495204232257683246832186746606209867995065328397706998373333635301971971100971689049587874048368145851710550307 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8528896471702447146725932789500604758452713040694844896320553917023328819167893572062712986235640495094039522440269533 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH1)) = N3.frac (8528896471702447146725932789500604758452713040694844896320553917023328819167893572062712986235640495094039522440269533) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8528896471702447146725932789500604758452713040694844896320553917023328819167893572062712986235640495094039522440269533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8528896471702447146725932789500604758452713040694844896320553917023328819167893572062712986235640495094039522440269533 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G038082P03AtanDown ^ 2)) * q11EdgeS000G038082P03AtanH1)) = q11EdgeS000G038082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G038082P03AtanDown ^ 2) 0 5 q11EdgeS000G038082P03AtanH1 q11EdgeS000G038082P03AtanH0 q11EdgeS000G038082P03AtanH1_exact hBridge33
theorem q11EdgeS000G038082P03AtanP0_exact : (q11EdgeS000G038082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G038082P03AtanP0 := by
  have hBridge1 : q11EdgeS000G038082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G038082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5afb5025d63f9554 : q11EdgeS000G038082P03AtanP1 = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P03AtanP1_exact : (q11EdgeS000G038082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G038082P03AtanP1 := by
  have hBridge1 : q11EdgeS000G038082P03AtanP1 = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5afb5025d63f9554
  have hBridge2 : q11EdgeS000G038082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10441327067 : Int) * (10441327067 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (109021310920066822489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P03AtanDown ^ 2) = (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) := pow_two q11EdgeS000G038082P03AtanDown
  have hBridge10 : (q11EdgeS000G038082P03AtanDown ^ 2) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (109021310920066822489 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (109021310920066822489 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P03AtanP0 * (q11EdgeS000G038082P03AtanDown ^ 2)) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109021310920066822489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (109021310920066822489 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P03AtanP0 * (q11EdgeS000G038082P03AtanDown ^ 2)) = q11EdgeS000G038082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P03AtanDown ^ 2) 0 q11EdgeS000G038082P03AtanP0 q11EdgeS000G038082P03AtanP1 q11EdgeS000G038082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_455f1b631d1552b5 : q11EdgeS000G038082P03AtanP2 = N3.frac (11885646234729881397099439025005036155121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P03AtanP2_exact : (q11EdgeS000G038082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G038082P03AtanP2 := by
  have hBridge1 : q11EdgeS000G038082P03AtanP2 = N3.frac (11885646234729881397099439025005036155121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_455f1b631d1552b5
  have hBridge2 : q11EdgeS000G038082P03AtanP1 = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5afb5025d63f9554
  have hBridge3 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10441327067 : Int) * (10441327067 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (109021310920066822489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P03AtanDown ^ 2) = (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) := pow_two q11EdgeS000G038082P03AtanDown
  have hBridge10 : (q11EdgeS000G038082P03AtanDown ^ 2) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109021310920066822489 : Int) * (109021310920066822489 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (11885646234729881397099439025005036155121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P03AtanP1 * (q11EdgeS000G038082P03AtanDown ^ 2)) = N3.frac (11885646234729881397099439025005036155121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11885646234729881397099439025005036155121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (11885646234729881397099439025005036155121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P03AtanP1 * (q11EdgeS000G038082P03AtanDown ^ 2)) = q11EdgeS000G038082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P03AtanDown ^ 2) 1 q11EdgeS000G038082P03AtanP1 q11EdgeS000G038082P03AtanP2 q11EdgeS000G038082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6b14f5d43aa613cb : q11EdgeS000G038082P03AtanP3 = N3.frac (1295788733642407930472680057020284683129442460974740175316169) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P03AtanP3_exact : (q11EdgeS000G038082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G038082P03AtanP3 := by
  have hBridge1 : q11EdgeS000G038082P03AtanP3 = N3.frac (1295788733642407930472680057020284683129442460974740175316169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6b14f5d43aa613cb
  have hBridge2 : q11EdgeS000G038082P03AtanP2 = N3.frac (11885646234729881397099439025005036155121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_455f1b631d1552b5
  have hBridge3 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10441327067 : Int) * (10441327067 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (109021310920066822489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P03AtanDown ^ 2) = (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) := pow_two q11EdgeS000G038082P03AtanDown
  have hBridge10 : (q11EdgeS000G038082P03AtanDown ^ 2) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11885646234729881397099439025005036155121 : Int) * (109021310920066822489 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1295788733642407930472680057020284683129442460974740175316169 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P03AtanP2 * (q11EdgeS000G038082P03AtanDown ^ 2)) = N3.frac (1295788733642407930472680057020284683129442460974740175316169) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1295788733642407930472680057020284683129442460974740175316169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1295788733642407930472680057020284683129442460974740175316169 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P03AtanP2 * (q11EdgeS000G038082P03AtanDown ^ 2)) = q11EdgeS000G038082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P03AtanDown ^ 2) 2 q11EdgeS000G038082P03AtanP2 q11EdgeS000G038082P03AtanP3 q11EdgeS000G038082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_6fb734c6384770dc : q11EdgeS000G038082P03AtanP4 = N3.frac (141268586417148606913935938795959308614279382490192400573783987356908402774524641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P03AtanP4_exact : (q11EdgeS000G038082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G038082P03AtanP4 := by
  have hBridge1 : q11EdgeS000G038082P03AtanP4 = N3.frac (141268586417148606913935938795959308614279382490192400573783987356908402774524641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6fb734c6384770dc
  have hBridge2 : q11EdgeS000G038082P03AtanP3 = N3.frac (1295788733642407930472680057020284683129442460974740175316169) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6b14f5d43aa613cb
  have hBridge3 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10441327067 : Int) * (10441327067 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (109021310920066822489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P03AtanDown ^ 2) = (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) := pow_two q11EdgeS000G038082P03AtanDown
  have hBridge10 : (q11EdgeS000G038082P03AtanDown ^ 2) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1295788733642407930472680057020284683129442460974740175316169 : Int) * (109021310920066822489 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (141268586417148606913935938795959308614279382490192400573783987356908402774524641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P03AtanP3 * (q11EdgeS000G038082P03AtanDown ^ 2)) = N3.frac (141268586417148606913935938795959308614279382490192400573783987356908402774524641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141268586417148606913935938795959308614279382490192400573783987356908402774524641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (141268586417148606913935938795959308614279382490192400573783987356908402774524641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P03AtanP3 * (q11EdgeS000G038082P03AtanDown ^ 2)) = q11EdgeS000G038082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P03AtanDown ^ 2) 3 q11EdgeS000G038082P03AtanP3 q11EdgeS000G038082P03AtanP4 q11EdgeS000G038082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2cbef441f6227e6c : q11EdgeS000G038082P03AtanP5 = N3.frac (15401286483022287012770977126633242032322484574353194842855068160850085263025574692480787962303451449) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P03AtanP5_exact : (q11EdgeS000G038082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G038082P03AtanP5 := by
  have hBridge1 : q11EdgeS000G038082P03AtanP5 = N3.frac (15401286483022287012770977126633242032322484574353194842855068160850085263025574692480787962303451449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2cbef441f6227e6c
  have hBridge2 : q11EdgeS000G038082P03AtanP4 = N3.frac (141268586417148606913935938795959308614279382490192400573783987356908402774524641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_6fb734c6384770dc
  have hBridge3 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10441327067 : Int) * (10441327067 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (109021310920066822489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P03AtanDown ^ 2) = (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) := pow_two q11EdgeS000G038082P03AtanDown
  have hBridge10 : (q11EdgeS000G038082P03AtanDown ^ 2) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (141268586417148606913935938795959308614279382490192400573783987356908402774524641 : Int) * (109021310920066822489 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (15401286483022287012770977126633242032322484574353194842855068160850085263025574692480787962303451449 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P03AtanP4 * (q11EdgeS000G038082P03AtanDown ^ 2)) = N3.frac (15401286483022287012770977126633242032322484574353194842855068160850085263025574692480787962303451449) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15401286483022287012770977126633242032322484574353194842855068160850085263025574692480787962303451449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (15401286483022287012770977126633242032322484574353194842855068160850085263025574692480787962303451449 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P03AtanP4 * (q11EdgeS000G038082P03AtanDown ^ 2)) = q11EdgeS000G038082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P03AtanDown ^ 2) 4 q11EdgeS000G038082P03AtanP4 q11EdgeS000G038082P03AtanP5 q11EdgeS000G038082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_eaf9567e7ae94080 : q11EdgeS000G038082P03AtanP6 = N3.frac (1679068442234595206005380313535556623892005981910202719728165312506331256489593813513768959136484795646875877879112836561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P03AtanP6_exact : (q11EdgeS000G038082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G038082P03AtanP6 := by
  have hBridge1 : q11EdgeS000G038082P03AtanP6 = N3.frac (1679068442234595206005380313535556623892005981910202719728165312506331256489593813513768959136484795646875877879112836561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_eaf9567e7ae94080
  have hBridge2 : q11EdgeS000G038082P03AtanP5 = N3.frac (15401286483022287012770977126633242032322484574353194842855068160850085263025574692480787962303451449) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_2cbef441f6227e6c
  have hBridge3 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10441327067 : Int) * (10441327067 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (109021310920066822489 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G038082P03AtanDown ^ 2) = (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanDown) := pow_two q11EdgeS000G038082P03AtanDown
  have hBridge10 : (q11EdgeS000G038082P03AtanDown ^ 2) = N3.frac (109021310920066822489) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15401286483022287012770977126633242032322484574353194842855068160850085263025574692480787962303451449 : Int) * (109021310920066822489 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1679068442234595206005380313535556623892005981910202719728165312506331256489593813513768959136484795646875877879112836561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G038082P03AtanP5 * (q11EdgeS000G038082P03AtanDown ^ 2)) = N3.frac (1679068442234595206005380313535556623892005981910202719728165312506331256489593813513768959136484795646875877879112836561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1679068442234595206005380313535556623892005981910202719728165312506331256489593813513768959136484795646875877879112836561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1679068442234595206005380313535556623892005981910202719728165312506331256489593813513768959136484795646875877879112836561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G038082P03AtanP5 * (q11EdgeS000G038082P03AtanDown ^ 2)) = q11EdgeS000G038082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G038082P03AtanDown ^ 2) 5 q11EdgeS000G038082P03AtanP5 q11EdgeS000G038082P03AtanP6 q11EdgeS000G038082P03AtanP5_exact hBridge19
def q11EdgeS000G038082P03AtanSeries : QI := ⟨((87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093 : Rat) / (45045 * 2 ^ 494)), ((87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G038082P03AtanShifted : QI := ⟨((87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093 : Rat) / (45045 * 2 ^ 494)), ((87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G038082P03AtanPositive : QI := ⟨((67357864810158137258442964420266286082142103035053751474194528170794220836239418857951355664279628441450164003675615910893600490051062831966767172324930229614630102313 : Rat) / (859165191650390625 * 2 ^ 494)), ((67357864810198103631018944440426719949222797525072496849680630352339150580403079418673225631612935360055840110308490150445996237165390067029880025142443933214332197591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G038082P03AtanValue : QI := ⟨((842681794025 : Rat) / 549755813888), ((421340897013 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ad5ec23da24317c8 : q11EdgeS000G038082P03AtanSeries.lo = N3.frac (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cab420071e66715e : q11EdgeS000G038082P03AtanSeries.hi = N3.frac (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P03AtanSeries_exact : atser q11EdgeS000G038082P03AtanRatio = q11EdgeS000G038082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G038082P03AtanRatio q11EdgeS000G038082P03AtanDown q11EdgeS000G038082P03AtanUp q11EdgeS000G038082P03AtanH0 q11EdgeS000G038082P03AtanP6 q11EdgeS000G038082P03AtanSeries
    q11EdgeS000G038082P03AtanDown_exact q11EdgeS000G038082P03AtanUp_exact q11EdgeS000G038082P03AtanH0_exact q11EdgeS000G038082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P03AtanDown = N3.frac (10441327067) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G038082P03AtanUp = N3.frac (41765308269) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G038082P03AtanH0 = N3.frac (8528896471702447146725932789500604758452713040694844896320553917023328819167893572062712986235640495094039522440269533) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_0f5213e246652abb
  have hBridge7 : q11EdgeS000G038082P03AtanP6 = N3.frac (1679068442234595206005380313535556623892005981910202719728165312506331256489593813513768959136484795646875877879112836561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_eaf9567e7ae94080
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (10441327067 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10441327067 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G038082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (10441327067 : Int) * (8528896471702447146725932789500604758452713040694844896320553917023328819167893572062712986235640495094039522440269533 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (89052997581627560963246402465835477877301309711390956503318608322248555270018875571353720124634591541506675576023340165688349711 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanH0) = N3.frac (89052997581627560963246402465835477877301309711390956503318608322248555270018875571353720124634591541506675576023340165688349711) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10441327067 : Int) * (1679068442234595206005380313535556623892005981910202719728165312506331256489593813513768959136484795646875877879112836561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (17531702773249604888252418415347753843954740943844912020954707359722870157252915288877066210216195644021688877688567414331516496587 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanP6) = N3.frac (17531702773249604888252418415347753843954740943844912020954707359722870157252915288877066210216195644021688877688567414331516496587) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17531702773249604888252418415347753843954740943844912020954707359722870157252915288877066210216195644021688877688567414331516496587 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (17531702773249604888252418415347753843954740943844912020954707359722870157252915288877066210216195644021688877688567414331516496587 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanP6) / (13 : Rat)) = N3.frac (17531702773249604888252418415347753843954740943844912020954707359722870157252915288877066210216195644021688877688567414331516496587) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((89052997581627560963246402465835477877301309711390956503318608322248555270018875571353720124634591541506675576023340165688349711 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (17531702773249604888252418415347753843954740943844912020954707359722870157252915288877066210216195644021688877688567414331516496587 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanH0) - ((q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanP6) / (13 : Rat))) = N3.frac (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((89052997581627560963246402465835477877301309711390956503318608322248555270018875571353720124634591541506675576023340165688349711 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (17531702773249604888252418415347753843954740943844912020954707359722870157252915288877066210216195644021688877688567414331516496587 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (87472505323538309791324535914084614532527815060639973773817654492036082496916508409418290871525005382409200838372603474251640903752948670397621027780003 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanH0) + ((q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanP6) / (13 : Rat))) = N3.frac (87472505323538309791324535914084614532527815060639973773817654492036082496916508409418290871525005382409200838372603474251640903752948670397621027780003) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((41765308269 : Int) * 274877906944 - (10441327067 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G038082P03AtanUp - q11EdgeS000G038082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((87472505323538309791324535914084614532527815060639973773817654492036082496916508409418290871525005382409200838372603474251640903752948670397621027780003 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanH0) + ((q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P03AtanUp - q11EdgeS000G038082P03AtanDown)) = N3.frac (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G038082P03AtanSeries.lo = N3.frac (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ad5ec23da24317c8
  have hBridge52 : q11EdgeS000G038082P03AtanSeries.hi = N3.frac (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cab420071e66715e
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanH0) - ((q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanP6) / (13 : Rat))) = q11EdgeS000G038082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanH0) + ((q11EdgeS000G038082P03AtanDown * q11EdgeS000G038082P03AtanP6) / (13 : Rat))) + (q11EdgeS000G038082P03AtanUp - q11EdgeS000G038082P03AtanDown)) = q11EdgeS000G038082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7fc3574ac3dffdc5 : q11EdgeS000G038082P03AtanShifted.lo = N3.frac (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae3e3b512cb33ca4 : q11EdgeS000G038082P03AtanShifted.hi = N3.frac (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P03AtanShifted_exact : atanS q11EdgeS000G038082P03AtanReduced = q11EdgeS000G038082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G038082P03AtanReduced q11EdgeS000G038082P03AtanRatio q11EdgeS000G038082P03AtanIndex q11EdgeS000G038082P03AtanSeries q11EdgeS000G038082P03AtanShifted
    q11EdgeS000G038082P03AtanIndex_exact q11EdgeS000G038082P03AtanRatio_exact q11EdgeS000G038082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P03AtanSeries.lo = N3.frac (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ad5ec23da24317c8
  have hBridge5 : q11EdgeS000G038082P03AtanSeries.hi = N3.frac (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_cab420071e66715e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G038082P03AtanSeries.lo) = N3.frac (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G038082P03AtanSeries.hi) = N3.frac (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G038082P03AtanShifted.lo = N3.frac (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7fc3574ac3dffdc5
  have hBridge17 : q11EdgeS000G038082P03AtanShifted.hi = N3.frac (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae3e3b512cb33ca4
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G038082P03AtanSeries.lo) = q11EdgeS000G038082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G038082P03AtanSeries.hi) = q11EdgeS000G038082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G038082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_313e8bb246314902 : q11EdgeS000G038082P03AtanPositive.lo = N3.frac (67357864810158137258442964420266286082142103035053751474194528170794220836239418857951355664279628441450164003675615910893600490051062831966767172324930229614630102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ef0c64f4b52b033f : q11EdgeS000G038082P03AtanPositive.hi = N3.frac (67357864810198103631018944440426719949222797525072496849680630352339150580403079418673225631612935360055840110308490150445996237165390067029880025142443933214332197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G038082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G038082P03AtanPositive_exact : atanP q11EdgeS000G038082P03AtanMagnitude = q11EdgeS000G038082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G038082P03AtanMagnitude q11EdgeS000G038082P03AtanReduced q11EdgeS000G038082P03AtanShifted q11EdgeS000G038082P03AtanPositive
    q11EdgeS000G038082P03AtanReduced_exact q11EdgeS000G038082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P03AtanMagnitude = N3.frac (139119035631885296271) (5284482003125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5284482003125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5284482003124999999 rfl
  have hInt7 : (1 : Int) * 5284482003125000000 < (139119035631885296271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 133834553628760296270 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G038082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G038082P03AtanShifted.lo = N3.frac (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7fc3574ac3dffdc5
  have hBridge24 : q11EdgeS000G038082P03AtanShifted.hi = N3.frac (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ae3e3b512cb33ca4
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (87472505325633698612821855106711449151811985572637399379715909981660384962330389800334643476723615038690895546256414532539913542793976902740721647269283 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67357864810158137258442964420266286082142103035053751474194528170794220836239418857951355664279628441450164003675615910893600490051062831966767172324930229614630102313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P03AtanShifted.hi) = N3.frac (67357864810158137258442964420266286082142103035053751474194528170794220836239418857951355664279628441450164003675615910893600490051062831966767172324930229614630102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (87472505323538309669829835695464852656938555442280039635211299751190842191700386406538800681762302430491132001574367661181336981371176489080211706432093 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (67357864810198103631018944440426719949222797525072496849680630352339150580403079418673225631612935360055840110308490150445996237165390067029880025142443933214332197591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P03AtanShifted.lo) = N3.frac (67357864810198103631018944440426719949222797525072496849680630352339150580403079418673225631612935360055840110308490150445996237165390067029880025142443933214332197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G038082P03AtanPositive.lo = N3.frac (67357864810158137258442964420266286082142103035053751474194528170794220836239418857951355664279628441450164003675615910893600490051062831966767172324930229614630102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_313e8bb246314902
  have hBridge46 : q11EdgeS000G038082P03AtanPositive.hi = N3.frac (67357864810198103631018944440426719949222797525072496849680630352339150580403079418673225631612935360055840110308490150445996237165390067029880025142443933214332197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef0c64f4b52b033f
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (67357864810158137258442964420266286082142103035053751474194528170794220836239418857951355664279628441450164003675615910893600490051062831966767172324930229614630102313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67357864810158137258442964420266286082142103035053751474194528170794220836239418857951355664279628441450164003675615910893600490051062831966767172324930229614630102313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G038082P03AtanShifted.hi) = q11EdgeS000G038082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (67357864810198103631018944440426719949222797525072496849680630352339150580403079418673225631612935360055840110308490150445996237165390067029880025142443933214332197591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (67357864810198103631018944440426719949222797525072496849680630352339150580403079418673225631612935360055840110308490150445996237165390067029880025142443933214332197591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G038082P03AtanShifted.lo) = q11EdgeS000G038082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G038082P03AtanValue_exact : atanI q11EdgeS000G038082P03AtanArgument = q11EdgeS000G038082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G038082P03AtanArgument q11EdgeS000G038082P03AtanMagnitude q11EdgeS000G038082P03AtanPositive q11EdgeS000G038082P03AtanValue
    q11EdgeS000G038082P03AtanMagnitude_exact q11EdgeS000G038082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P03AtanArgument = N3.frac (139119035631885296271) (5284482003125000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5284482003125000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5284482003124999999 rfl
  have hInt7 : (0 : Int) * 5284482003125000000 ≤ (139119035631885296271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139119035631885296271 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G038082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G038082P03AtanPositive.lo = N3.frac (67357864810158137258442964420266286082142103035053751474194528170794220836239418857951355664279628441450164003675615910893600490051062831966767172324930229614630102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_313e8bb246314902
  have hBridge10 : q11EdgeS000G038082P03AtanPositive.hi = N3.frac (67357864810198103631018944440426719949222797525072496849680630352339150580403079418673225631612935360055840110308490150445996237165390067029880025142443933214332197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ef0c64f4b52b033f
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1685363588050 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (67357864810158137258442964420266286082142103035053751474194528170794220836239418857951355664279628441450164003675615910893600490051062831966767172324930229614630102313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4951349736524099386746561110738994926127888443399292270115576498000532409232815168465282632954534919767647547105970480418270058665337962580977069211384978296052645888 rfl
  have hInt13 : (67357864810158137258442964420266286082142103035053751474194528170794220836239418857951355664279628441450164003675615910893600490051062831966767172324930229614630102313 : Int) * 1099511627776 < ((1685363588050 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 38992138841283360007810953644271372649636362599208090695650275141475989457997291818509463745950151280511853738007704934683434336482643541050848236388615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G038082P03AtanPositive.lo) = N3.frac (1685363588050) 1099511627776 := root129_rdn_cert (1685363588050 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1685363588052 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (67357864810198103631018944440426719949222797525072496849680630352339150580403079418673225631612935360055840110308490150445996237165390067029880025142443933214332197591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4951352526034518197240984220021447215428549954788446200280094343469669408038845566742772271179524996429851825745104615530158658889951353920751889706226466087675887615 rfl
  have hInt17 : (67357864810198103631018944440426719949222797525072496849680630352339150580403079418673225631612935360055840110308490150445996237165390067029880025142443933214332197591 : Int) * 1099511627776 ≤ (1685363588052 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38992136051772941197316530534988920360335701087818936765485757296006852459191261420231974107725161203849649459368570799571545736258030149711073415893773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G038082P03AtanPositive.hi) = N3.frac (1685363588052) 1099511627776 := root129_rup_cert (1685363588052 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G038082P03AtanValue.lo = N3.frac (842681794025) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G038082P03AtanValue.hi = N3.frac (421340897013) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1685363588050 : Int) * 549755813888 = (842681794025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G038082P03AtanPositive.lo) = q11EdgeS000G038082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1685363588052 : Int) * 274877906944 = (421340897013 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G038082P03AtanPositive.hi) = q11EdgeS000G038082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G038082P03 : EV := ⟨⟨((-713836906499 : Rat) / 1099511627776), ((-713836906493 : Rat) / 1099511627776)⟩, ⟨((1268547590619 : Rat) / 2199023255552), ((39642112207 : Rat) / 68719476736)⟩, ⟨((842681794025 : Rat) / 549755813888), ((421340897013 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G038082P03AtU_exact : edge q11EdgeS000G038082P03U q11EdgeS000G038082Y = q11EdgeS000G038082P03 := by
  refine q11Edge082_exact q11EdgeS000G038082P03U q11EdgeS000G038082Y q11EdgeS000G038082P03LogArgument q11EdgeS000G038082P03AtanArgument q11EdgeS000G038082P03LogValue q11EdgeS000G038082P03AtanValue q11EdgeS000G038082P03
    q11EdgeS000G038082P03LogArgument_exact q11EdgeS000G038082P03AtanArgument_exact q11EdgeS000G038082P03LogValue_exact q11EdgeS000G038082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G038082P03U = N3.frac (139119035631885296271) (78193162239570051250) := rfl
  have hBridge5 : q11EdgeS000G038082Y = N3.frac (4227585602500000) (62554529791656041) := rfl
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
  have hInt17 : 0 < (78193162239570051250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78193162239570051249 rfl
  have hInt18 : (0 : Int) * 78193162239570051250 ≤ (139119035631885296271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139119035631885296271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G038082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62554529791656041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62554529791656040 rfl
  have hInt22 : (0 : Int) * 62554529791656041 ≤ (4227585602500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4227585602500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G038082P03LogValue.lo = N3.frac (1268547590619) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G038082P03LogValue.hi = N3.frac (39642112207) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1268547590619 : Int) * (2199023255552 : Int) = (1268547590619 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P03LogValue.lo) = N3.frac (1268547590619) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (39642112207 : Int) * (68719476736 : Int) = (39642112207 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P03LogValue.hi) = N3.frac (39642112207) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G038082P03AtanValue.lo = N3.frac (842681794025) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G038082P03AtanValue.hi = N3.frac (421340897013) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1268547590619 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-930475664933 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P03LogValue.lo) - (1 : Rat)) = N3.frac (-930475664933) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (78193162239570051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (139119035631885296271 : Int) * (-930475664933 : Int) * (171948582189965049456534487040000 : Int) = (-129446877184416190864144430364843 : Int) * 78193162239570051250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P03LogValue.lo) - (1 : Rat))) = N3.frac (-129446877184416190864144430364843) (171948582189965049456534487040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4227585602500000 : Int) * (842681794025 : Int) * (1074678638687281559103340544 : Int) = (111328419372155016408203125 : Int) * 62554529791656041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G038082Y * q11EdgeS000G038082P03AtanValue.lo) = N3.frac (111328419372155016408203125) (1074678638687281559103340544) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074678638687281559103340544 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171948582189965049456534487040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-129446877184416190864144430364843 : Int) * 1074678638687281559103340544 + (111328419372155016408203125 : Int) * 171948582189965049456534487040000) * (171948582189965049456534487040000 : Int) = (-111634330084871388238831930364843 : Int) * 171948582189965049456534487040000 * 1074678638687281559103340544 := rfl
  have hBridge57 : ((q11EdgeS000G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P03AtanValue.lo)) = N3.frac (-111634330084871388238831930364843) (171948582189965049456534487040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((39642112207 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-29077364529 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P03LogValue.hi) - (1 : Rat)) = N3.frac (-29077364529) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (78193162239570051250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5373393193436407795516702720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (139119035631885296271 : Int) * (-29077364529 : Int) * (5373393193436407795516702720000 : Int) = (-4045214911991268615187031371359 : Int) * 78193162239570051250 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS000G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P03LogValue.hi) - (1 : Rat))) = N3.frac (-4045214911991268615187031371359) (5373393193436407795516702720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62554529791656041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (537339319343640779551670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4227585602500000 : Int) * (421340897013 : Int) * (537339319343640779551670272 : Int) = (55664209686143564229140625 : Int) * 62554529791656041 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G038082Y * q11EdgeS000G038082P03AtanValue.hi) = N3.frac (55664209686143564229140625) (537339319343640779551670272) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5373393193436407795516702720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (537339319343640779551670272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5373393193436407795516702720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4045214911991268615187031371359 : Int) * 537339319343640779551670272 + (55664209686143564229140625 : Int) * 5373393193436407795516702720000) * (5373393193436407795516702720000 : Int) = (-3488572815129832972895625121359 : Int) * 5373393193436407795516702720000 * 537339319343640779551670272 := rfl
  have hBridge77 : ((q11EdgeS000G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P03AtanValue.hi)) = N3.frac (-3488572815129832972895625121359) (5373393193436407795516702720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171948582189965049456534487040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-713836906499 : Int) * 171948582189965049456534487040000 ≤ (-111634330084871388238831930364843 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73469350895161781408598780280832 rfl
  have hInt80 : (-111634330084871388238831930364843 : Int) * 1099511627776 < ((-713836906499 : Int)+1) * 171948582189965049456534487040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98479231294803268047935706759167 rfl
  have hBridge81 : (rdn ((q11EdgeS000G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P03AtanValue.lo))) = N3.frac (-713836906499) 1099511627776 := root129_rdn_cert (-713836906499 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5373393193436407795516702720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-713836906493 : Int)-1) * 5373393193436407795516702720000 < (-3488572815129832972895625121359 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55713256043126617323828412415 rfl
  have hInt84 : (-3488572815129832972895625121359 : Int) * 1099511627776 ≤ (-713836906493 : Int) * 5373393193436407795516702720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5317679937393281178192874307584 rfl
  have hBridge85 : (rup ((q11EdgeS000G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P03AtanValue.hi))) = N3.frac (-713836906493) 1099511627776 := root129_rup_cert (-713836906493 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G038082P03.g.lo = N3.frac (-713836906499) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-713836906499 : Int) * 1099511627776 = (-713836906499 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P03AtanValue.lo))) = q11EdgeS000G038082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G038082P03.g.hi = N3.frac (-713836906493) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-713836906493 : Int) * 1099511627776 = (-713836906493 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G038082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS000G038082Y * q11EdgeS000G038082P03AtanValue.hi))) = q11EdgeS000G038082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G038082P03.l.lo = N3.frac (1268547590619) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1268547590619 : Int) * 2199023255552 = (1268547590619 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P03LogValue.lo) = q11EdgeS000G038082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G038082P03.l.hi = N3.frac (39642112207) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (39642112207 : Int) * 68719476736 = (39642112207 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G038082P03LogValue.hi) = q11EdgeS000G038082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G038082P03.a.lo = N3.frac (842681794025) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (842681794025 : Int) * 549755813888 = (842681794025 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G038082P03AtanValue.lo = q11EdgeS000G038082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G038082P03.a.hi = N3.frac (421340897013) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (421340897013 : Int) * 274877906944 = (421340897013 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G038082P03AtanValue.hi = q11EdgeS000G038082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G038082P03_exact : edge (q11EdgeS000G038082X - pinnedEdge 3) q11EdgeS000G038082Y = q11EdgeS000G038082P03 := by
  rw [q11EdgeS000G038082P03U_exact]
  exact q11EdgeS000G038082P03AtU_exact

end Li2Lean.P0.Q11Data
end
