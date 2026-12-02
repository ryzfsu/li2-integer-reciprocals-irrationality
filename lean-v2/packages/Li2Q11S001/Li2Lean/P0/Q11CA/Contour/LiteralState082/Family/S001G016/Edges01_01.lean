/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G016.Coordinates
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
def q11EdgeS001G016082P01U : Rat := ((79312987543451221103 : Rat) / 39135948127472922500)
def q11EdgeS001G016082P01LogArgument : Rat := ((6305595669836427973754849665341792536609 : Rat) / 1531622435836251348985405970691006250000)
def q11EdgeS001G016082P01AtanArgument : Rat := ((79312987543451221103 : Rat) / 3878875709375000000)
theorem q11EdgeS001G016082P01U_exact : q11EdgeS001G016082X - pinnedEdge 1 = q11EdgeS001G016082P01U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187977936182507134081 : Int) * 32 - (12 : Int) * 78271896254945845000) * (39135948127472922500 : Int) = (79312987543451221103 : Int) * 78271896254945845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G016082X - pinnedEdge 1) = N3.frac (79312987543451221103) (39135948127472922500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082P01U = N3.frac (79312987543451221103) (39135948127472922500) := rfl
  have hInt9 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (79312987543451221103 : Int) * 39135948127472922500 = (79312987543451221103 : Int) * 39135948127472922500 := rfl
  have hBridge12 : (q11EdgeS001G016082X - pinnedEdge 1) = q11EdgeS001G016082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G016082P01LogArgument_exact : q11EdgeS001G016082P01U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082P01LogArgument := by
  have hBridge1 : q11EdgeS001G016082P01U = N3.frac (79312987543451221103) (39135948127472922500) := rfl
  have hInt2 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (79312987543451221103 : Int) * (79312987543451221103 : Int) * (1531622435836251348985405970691006250000 : Int) = (6290549993067648564291959040341792536609 : Int) * 39135948127472922500 * 39135948127472922500 := rfl
  have hBridge6 : (q11EdgeS001G016082P01U * q11EdgeS001G016082P01U) = N3.frac (6290549993067648564291959040341792536609) (1531622435836251348985405970691006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01U ^ 2) = (q11EdgeS001G016082P01U * q11EdgeS001G016082P01U) := pow_two q11EdgeS001G016082P01U
  have hBridge8 : (q11EdgeS001G016082P01U ^ 2) = N3.frac (6290549993067648564291959040341792536609) (1531622435836251348985405970691006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt10 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245059589733800215837664955310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1551550283750000 : Int) * (1551550283750000 : Int) * (245059589733800215837664955310561 : Int) = (2407308283004705514062500000000 : Int) * 15654379250989169 * 15654379250989169 := rfl
  have hBridge14 : (q11EdgeS001G016082Y * q11EdgeS001G016082Y) = N3.frac (2407308283004705514062500000000) (245059589733800215837664955310561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G016082Y ^ 2) = (q11EdgeS001G016082Y * q11EdgeS001G016082Y) := pow_two q11EdgeS001G016082Y
  have hBridge16 : (q11EdgeS001G016082Y ^ 2) = N3.frac (2407308283004705514062500000000) (245059589733800215837664955310561) := hBridge15.trans hBridge14
  have hInt17 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245059589733800215837664955310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((6290549993067648564291959040341792536609 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 1531622435836251348985405970691006250000) * (1531622435836251348985405970691006250000 : Int) = (6305595669836427973754849665341792536609 : Int) * 1531622435836251348985405970691006250000 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082P01U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (6305595669836427973754849665341792536609) (1531622435836251348985405970691006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082P01LogArgument = N3.frac (6305595669836427973754849665341792536609) (1531622435836251348985405970691006250000) := rfl
  have hInt23 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6305595669836427973754849665341792536609 : Int) * 1531622435836251348985405970691006250000 = (6305595669836427973754849665341792536609 : Int) * 1531622435836251348985405970691006250000 := rfl
  have hBridge26 : ((q11EdgeS001G016082P01U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082P01AtanArgument_exact : q11EdgeS001G016082P01U / q11EdgeS001G016082Y = q11EdgeS001G016082P01AtanArgument := by
  have hBridge1 : q11EdgeS001G016082P01U = N3.frac (79312987543451221103) (39135948127472922500) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3878875709375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (79312987543451221103 : Int) * 15654379250989169 * (3878875709375000000 : Int) = (79312987543451221103 : Int) * 39135948127472922500 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082P01U / q11EdgeS001G016082Y) = N3.frac (79312987543451221103) (3878875709375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082P01AtanArgument = N3.frac (79312987543451221103) (3878875709375000000) := rfl
  have hInt10 : (3878875709375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3878875709375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (79312987543451221103 : Int) * 3878875709375000000 = (79312987543451221103 : Int) * 3878875709375000000 := rfl
  have hBridge13 : (q11EdgeS001G016082P01U / q11EdgeS001G016082Y) = q11EdgeS001G016082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082P01LogK : Int := 2
def q11EdgeS001G016082P01LogDown : Rat := ((1131655491069 : Rat) / 1099511627776)
def q11EdgeS001G016082P01LogUp : Rat := ((565827745535 : Rat) / 549755813888)
def q11EdgeS001G016082P01LogY : Rat := ((32143863293 : Rat) / 2231167118845)
theorem q11EdgeS001G016082P01LogK_exact : logRed q11EdgeS001G016082P01LogArgument = q11EdgeS001G016082P01LogK := by
  have hBridge1 : q11EdgeS001G016082P01LogArgument = N3.frac (6305595669836427973754849665341792536609) (1531622435836251348985405970691006250000) := rfl
  have hInt2 : (1531622435836251348985405970691006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-42058641312497405268018203032337619711 : Int) * 6305595669836427973754849665341792536609 + (173152847812971501556377672601974988462 : Int) * 1531622435836251348985405970691006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082P01LogArgument.num = (6305595669836427973754849665341792536609 : Int) ∧ q11EdgeS001G016082P01LogArgument.den = (1531622435836251348985405970691006250000 : Nat) := N3.canonical hInt2 (-42058641312497405268018203032337619711) (173152847812971501556377672601974988462) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6305595669836427973754849665341792536609 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (6305595669836427973754849665341792536609 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 6305595669836427973754849665341792536609 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1531622435836251348985405970691006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1531622435836251348985405970691006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1531622435836251348985405970691006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6305595669836427973754849665341792536609 : Int) * 1 * (6126489743345005395941623882764025000000 : Int) = (6305595669836427973754849665341792536609 : Int) * 1531622435836251348985405970691006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G016082P01LogArgument / pow2z (2 : Int)) = N3.frac (6305595669836427973754849665341792536609) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6126489743345005395941623882764025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126489743345005395941623882764024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (6305595669836427973754849665341792536609 : Int) * 3 ≤ (4 : Int) * 6126489743345005395941623882764025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5589171963870737662501946535030722390173 rfl
  have hBridge42 : (q11EdgeS001G016082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6126489743345005395941623882764025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6126489743345005395941623882764024999999 rfl
  have hInt45 : (2 : Int) * 6126489743345005395941623882764025000000 ≤ (6305595669836427973754849665341792536609 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6663807522819273129381301230497327609827 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G016082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 130 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G016082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6305595669836427973754849665341792536609 : Int) - (Nat.log2 1531622435836251348985405970691006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G016082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G016082P01LogDown_exact : rdn (q11EdgeS001G016082P01LogArgument / pow2z q11EdgeS001G016082P01LogK) = q11EdgeS001G016082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G016082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P01LogArgument = N3.frac (6305595669836427973754849665341792536609) (1531622435836251348985405970691006250000) := rfl
  have hInt10 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6305595669836427973754849665341792536609 : Int) * 1 * (6126489743345005395941623882764025000000 : Int) = (6305595669836427973754849665341792536609 : Int) * 1531622435836251348985405970691006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P01LogArgument / pow2z q11EdgeS001G016082P01LogK) = N3.frac (6305595669836427973754849665341792536609) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6126489743345005395941623882764025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1131655491069 : Int) * 6126489743345005395941623882764025000000 ≤ (6305595669836427973754849665341792536609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4864129051803007607501966906656936251584 rfl
  have hInt18 : (6305595669836427973754849665341792536609 : Int) * 1099511627776 < ((1131655491069 : Int)+1) * 6126489743345005395941623882764025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1262360691541997788439656976107088748415 rfl
  have hBridge19 : (rdn (q11EdgeS001G016082P01LogArgument / pow2z q11EdgeS001G016082P01LogK)) = N3.frac (1131655491069) 1099511627776 := root129_rdn_cert (1131655491069 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P01LogDown = N3.frac (1131655491069) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131655491069 : Int) * 1099511627776 = (1131655491069 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G016082P01LogArgument / pow2z q11EdgeS001G016082P01LogK)) = q11EdgeS001G016082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P01LogUp_exact : rup (q11EdgeS001G016082P01LogArgument / pow2z q11EdgeS001G016082P01LogK) = q11EdgeS001G016082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G016082P01LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P01LogArgument = N3.frac (6305595669836427973754849665341792536609) (1531622435836251348985405970691006250000) := rfl
  have hInt10 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6126489743345005395941623882764025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6305595669836427973754849665341792536609 : Int) * 1 * (6126489743345005395941623882764025000000 : Int) = (6305595669836427973754849665341792536609 : Int) * 1531622435836251348985405970691006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P01LogArgument / pow2z q11EdgeS001G016082P01LogK) = N3.frac (6305595669836427973754849665341792536609) (6126489743345005395941623882764025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6126489743345005395941623882764025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1131655491070 : Int)-1) * 6126489743345005395941623882764025000000 < (6305595669836427973754849665341792536609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4864129051803007607501966906656936251583 rfl
  have hInt18 : (6305595669836427973754849665341792536609 : Int) * 1099511627776 ≤ (1131655491070 : Int) * 6126489743345005395941623882764025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1262360691541997788439656976107088748416 rfl
  have hBridge19 : (rup (q11EdgeS001G016082P01LogArgument / pow2z q11EdgeS001G016082P01LogK)) = N3.frac (1131655491070) 1099511627776 := root129_rup_cert (1131655491070 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P01LogUp = N3.frac (565827745535) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1131655491070 : Int) * 549755813888 = (565827745535 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G016082P01LogArgument / pow2z q11EdgeS001G016082P01LogK)) = q11EdgeS001G016082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P01LogY_exact : logCoordinate q11EdgeS001G016082P01LogDown = q11EdgeS001G016082P01LogY := by
  have hBridge1 : q11EdgeS001G016082P01LogDown = N3.frac (1131655491069) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1131655491069 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (32143863293 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082P01LogDown - (1 : Rat)) = N3.frac (32143863293) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1131655491069 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2231167118845 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082P01LogDown + (1 : Rat)) = N3.frac (2231167118845) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32143863293 : Int) * 1099511627776 * (2231167118845 : Int) = (32143863293 : Int) * 1099511627776 * (2231167118845 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082P01LogDown - (1 : Rat)) / (q11EdgeS001G016082P01LogDown + (1 : Rat))) = N3.frac (32143863293) (2231167118845) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082P01LogDown = ((q11EdgeS001G016082P01LogDown - (1 : Rat)) / (q11EdgeS001G016082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082P01LogDown = N3.frac (32143863293) (2231167118845) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hInt23 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32143863293 : Int) * 2231167118845 = (32143863293 : Int) * 2231167118845 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082P01LogDown = q11EdgeS001G016082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082P01LogH0 : Rat := ((302681762435473818376955754421341069836572099398222572566364826891085658374843958377553967104855523233183031495412513997192516 : Rat) / 302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875)
def q11EdgeS001G016082P01LogH1 : Rat := ((20268650616106755993189624688203954202247915580284561374068942542074378902856540227749140311501239009 : Rat) / 60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875)
def q11EdgeS001G016082P01LogH2 : Rat := ((2442992802861817817882990204087624722486965781843655973229798973985194333216 : Rat) / 12213153083644785471862971944762018427629080028421960947775413822205425296875)
def q11EdgeS001G016082P01LogH3 : Rat := ((350538459371379299864766460910997854637440993040809 : Rat) / 2453373097381900590430619537308173876550958607361875)
def q11EdgeS001G016082P01LogH4 : Rat := ((54768472885892673550708916 : Rat) / 492832564509294737059268475)
def q11EdgeS001G016082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P01LogP1 : Rat := ((1033227947399072803849 : Rat) / 4978106712215098354134025)
def q11EdgeS001G016082P01LogP2 : Rat := ((1067559991286501156808131038777902429214801 : Rat) / 24781546438201016064955752902102766429807662700625)
def q11EdgeS001G016082P01LogP3 : Rat := ((1103032818522323638061708331415872384870424128053245886560569049 : Rat) / 123365182663078641129929009543050691188172525539615767149246604264701265625)
def q11EdgeS001G016082P01LogP4 : Rat := ((1139684334995634425849238833821513626934637707540330957393201503565164480349397469601 : Rat) / 614125043868713465741010437375796243727080135719898255744782762475014415192311773674230868375390625)
def q11EdgeS001G016082P01LogP5 : Rat := ((1177553706130416634852223595280321713565806036468649811813043585702267556747122549058733250518416813294249 : Rat) / 3057180003022234236778752279545538004864458295123465312865164263906804172587745087899166250265417783404600969678542978515625)
def q11EdgeS001G016082P01LogP6 : Rat := ((1216681398737301353071258380269473777547913209828172649666760998864209966839184071109622652369461223754849531670602486696764401 : Rat) / 15218968293494758926286040141429553872755113856355079246157916811714315489691389058409934807859916562860735483862944086754564758133135023476806640625)
theorem q11EdgeS001G016082P01LogH6_exact : hsum (q11EdgeS001G016082P01LogY ^ 2) 6 0 = q11EdgeS001G016082P01LogH6 := by
  have hBridge1 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hInt2 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32143863293 : Int) * (32143863293 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 2231167118845 * 2231167118845 := rfl
  have hBridge6 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01LogY ^ 2) = (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) := pow_two q11EdgeS001G016082P01LogY
  have hBridge8 : (q11EdgeS001G016082P01LogY ^ 2) = N3.frac (1033227947399072803849) (4978106712215098354134025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082P01LogH5_exact : hsum (q11EdgeS001G016082P01LogY ^ 2) 5 1 = q11EdgeS001G016082P01LogH5 := by
  have hBridge1 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hInt2 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32143863293 : Int) * (32143863293 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 2231167118845 * 2231167118845 := rfl
  have hBridge6 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01LogY ^ 2) = (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) := pow_two q11EdgeS001G016082P01LogY
  have hBridge8 : (q11EdgeS001G016082P01LogY ^ 2) = N3.frac (1033227947399072803849) (4978106712215098354134025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1033227947399072803849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4978106712215098354134025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH6)) = q11EdgeS001G016082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P01LogY ^ 2) 5 0 q11EdgeS001G016082P01LogH6 q11EdgeS001G016082P01LogH5 q11EdgeS001G016082P01LogH6_exact hBridge32
theorem q11EdgeS001G016082P01LogH4_exact : hsum (q11EdgeS001G016082P01LogY ^ 2) 4 2 = q11EdgeS001G016082P01LogH4 := by
  have hBridge1 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hInt2 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32143863293 : Int) * (32143863293 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 2231167118845 * 2231167118845 := rfl
  have hBridge6 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01LogY ^ 2) = (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) := pow_two q11EdgeS001G016082P01LogY
  have hBridge8 : (q11EdgeS001G016082P01LogY ^ 2) = N3.frac (1033227947399072803849) (4978106712215098354134025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P01LogH4 = N3.frac (54768472885892673550708916) (492832564509294737059268475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54759173834366081895474275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1033227947399072803849 : Int) * (1 : Int) * (54759173834366081895474275 : Int) = (1033227947399072803849 : Int) * 4978106712215098354134025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH5) = N3.frac (1033227947399072803849) (54759173834366081895474275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54759173834366081895474275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (492832564509294737059268475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54759173834366081895474275 + (1033227947399072803849 : Int) * 9) * (492832564509294737059268475 : Int) = (54768472885892673550708916 : Int) * 9 * 54759173834366081895474275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH5)) = N3.frac (54768472885892673550708916) (492832564509294737059268475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (492832564509294737059268475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (492832564509294737059268475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54768472885892673550708916 : Int) * 492832564509294737059268475 = (54768472885892673550708916 : Int) * 492832564509294737059268475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH5)) = q11EdgeS001G016082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P01LogY ^ 2) 4 1 q11EdgeS001G016082P01LogH5 q11EdgeS001G016082P01LogH4 q11EdgeS001G016082P01LogH5_exact hBridge32
theorem q11EdgeS001G016082P01LogH3_exact : hsum (q11EdgeS001G016082P01LogY ^ 2) 3 3 = q11EdgeS001G016082P01LogH3 := by
  have hBridge1 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hInt2 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32143863293 : Int) * (32143863293 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 2231167118845 * 2231167118845 := rfl
  have hBridge6 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01LogY ^ 2) = (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) := pow_two q11EdgeS001G016082P01LogY
  have hBridge8 : (q11EdgeS001G016082P01LogY ^ 2) = N3.frac (1033227947399072803849) (4978106712215098354134025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P01LogH3 = N3.frac (350538459371379299864766460910997854637440993040809) (2453373097381900590430619537308173876550958607361875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P01LogH4 = N3.frac (54768472885892673550708916) (492832564509294737059268475) := rfl
  have hInt19 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (492832564509294737059268475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2453373097381900590430619537308173876550958607361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1033227947399072803849 : Int) * (54768472885892673550708916 : Int) * (2453373097381900590430619537308173876550958607361875 : Int) = (56588316822072660392241295544443701589763417684 : Int) * 4978106712215098354134025 * 492832564509294737059268475 := rfl
  have hBridge23 : ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH4) = N3.frac (56588316822072660392241295544443701589763417684) (2453373097381900590430619537308173876550958607361875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2453373097381900590430619537308173876550958607361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2453373097381900590430619537308173876550958607361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2453373097381900590430619537308173876550958607361875 + (56588316822072660392241295544443701589763417684 : Int) * 7) * (2453373097381900590430619537308173876550958607361875 : Int) = (350538459371379299864766460910997854637440993040809 : Int) * 7 * 2453373097381900590430619537308173876550958607361875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH4)) = N3.frac (350538459371379299864766460910997854637440993040809) (2453373097381900590430619537308173876550958607361875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2453373097381900590430619537308173876550958607361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2453373097381900590430619537308173876550958607361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (350538459371379299864766460910997854637440993040809 : Int) * 2453373097381900590430619537308173876550958607361875 = (350538459371379299864766460910997854637440993040809 : Int) * 2453373097381900590430619537308173876550958607361875 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH4)) = q11EdgeS001G016082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P01LogY ^ 2) 3 2 q11EdgeS001G016082P01LogH4 q11EdgeS001G016082P01LogH3 q11EdgeS001G016082P01LogH4_exact hBridge32
theorem q11EdgeS001G016082P01LogH2_exact : hsum (q11EdgeS001G016082P01LogY ^ 2) 2 4 = q11EdgeS001G016082P01LogH2 := by
  have hBridge1 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hInt2 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32143863293 : Int) * (32143863293 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 2231167118845 * 2231167118845 := rfl
  have hBridge6 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01LogY ^ 2) = (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) := pow_two q11EdgeS001G016082P01LogY
  have hBridge8 : (q11EdgeS001G016082P01LogY ^ 2) = N3.frac (1033227947399072803849) (4978106712215098354134025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P01LogH2 = N3.frac (2442992802861817817882990204087624722486965781843655973229798973985194333216) (12213153083644785471862971944762018427629080028421960947775413822205425296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P01LogH3 = N3.frac (350538459371379299864766460910997854637440993040809) (2453373097381900590430619537308173876550958607361875) := rfl
  have hInt19 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2453373097381900590430619537308173876550958607361875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12213153083644785471862971944762018427629080028421960947775413822205425296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1033227947399072803849 : Int) * (350538459371379299864766460910997854637440993040809 : Int) * (12213153083644785471862971944762018427629080028421960947775413822205425296875 : Int) = (362186132860723510395815135221036961149776159263783674716209544109273841 : Int) * 4978106712215098354134025 * 2453373097381900590430619537308173876550958607361875 := rfl
  have hBridge23 : ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH3) = N3.frac (362186132860723510395815135221036961149776159263783674716209544109273841) (12213153083644785471862971944762018427629080028421960947775413822205425296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12213153083644785471862971944762018427629080028421960947775413822205425296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12213153083644785471862971944762018427629080028421960947775413822205425296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12213153083644785471862971944762018427629080028421960947775413822205425296875 + (362186132860723510395815135221036961149776159263783674716209544109273841 : Int) * 5) * (12213153083644785471862971944762018427629080028421960947775413822205425296875 : Int) = (2442992802861817817882990204087624722486965781843655973229798973985194333216 : Int) * 5 * 12213153083644785471862971944762018427629080028421960947775413822205425296875 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH3)) = N3.frac (2442992802861817817882990204087624722486965781843655973229798973985194333216) (12213153083644785471862971944762018427629080028421960947775413822205425296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12213153083644785471862971944762018427629080028421960947775413822205425296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12213153083644785471862971944762018427629080028421960947775413822205425296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2442992802861817817882990204087624722486965781843655973229798973985194333216 : Int) * 12213153083644785471862971944762018427629080028421960947775413822205425296875 = (2442992802861817817882990204087624722486965781843655973229798973985194333216 : Int) * 12213153083644785471862971944762018427629080028421960947775413822205425296875 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH3)) = q11EdgeS001G016082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P01LogY ^ 2) 2 3 q11EdgeS001G016082P01LogH3 q11EdgeS001G016082P01LogH2 q11EdgeS001G016082P01LogH3_exact hBridge32
theorem q11EdgeS001G016082P01LogH1_exact : hsum (q11EdgeS001G016082P01LogY ^ 2) 1 5 = q11EdgeS001G016082P01LogH1 := by
  have hBridge1 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hInt2 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32143863293 : Int) * (32143863293 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 2231167118845 * 2231167118845 := rfl
  have hBridge6 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01LogY ^ 2) = (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) := pow_two q11EdgeS001G016082P01LogY
  have hBridge8 : (q11EdgeS001G016082P01LogY ^ 2) = N3.frac (1033227947399072803849) (4978106712215098354134025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P01LogH1 = N3.frac (20268650616106755993189624688203954202247915580284561374068942542074378902856540227749140311501239009) (60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P01LogH2 = N3.frac (2442992802861817817882990204087624722486965781843655973229798973985194333216) (12213153083644785471862971944762018427629080028421960947775413822205425296875) := rfl
  have hInt19 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12213153083644785471862971944762018427629080028421960947775413822205425296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1033227947399072803849 : Int) * (2442992802861817817882990204087624722486965781843655973229798973985194333216 : Int) * (60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875 : Int) = (2524168439211623736280254802678159254271101527918934491111380398903201510251696499521655113348384 : Int) * 4978106712215098354134025 * 12213153083644785471862971944762018427629080028421960947775413822205425296875 := rfl
  have hBridge23 : ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH2) = N3.frac (2524168439211623736280254802678159254271101527918934491111380398903201510251696499521655113348384) (60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875 + (2524168439211623736280254802678159254271101527918934491111380398903201510251696499521655113348384 : Int) * 3) * (60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875 : Int) = (20268650616106755993189624688203954202247915580284561374068942542074378902856540227749140311501239009 : Int) * 3 * 60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH2)) = N3.frac (20268650616106755993189624688203954202247915580284561374068942542074378902856540227749140311501239009) (60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20268650616106755993189624688203954202247915580284561374068942542074378902856540227749140311501239009 : Int) * 60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875 = (20268650616106755993189624688203954202247915580284561374068942542074378902856540227749140311501239009 : Int) * 60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH2)) = q11EdgeS001G016082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P01LogY ^ 2) 1 4 q11EdgeS001G016082P01LogH2 q11EdgeS001G016082P01LogH1 q11EdgeS001G016082P01LogH2_exact hBridge32
theorem q11EdgeS001G016082P01LogH0_exact : hsum (q11EdgeS001G016082P01LogY ^ 2) 0 6 = q11EdgeS001G016082P01LogH0 := by
  have hBridge1 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hInt2 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (32143863293 : Int) * (32143863293 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 2231167118845 * 2231167118845 := rfl
  have hBridge6 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01LogY ^ 2) = (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) := pow_two q11EdgeS001G016082P01LogY
  have hBridge8 : (q11EdgeS001G016082P01LogY ^ 2) = N3.frac (1033227947399072803849) (4978106712215098354134025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P01LogH0 = N3.frac (302681762435473818376955754421341069836572099398222572566364826891085658374843958377553967104855523233183031495412513997192516) (302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P01LogH1 = N3.frac (20268650616106755993189624688203954202247915580284561374068942542074378902856540227749140311501239009) (60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875) := rfl
  have hInt19 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1033227947399072803849 : Int) * (20268650616106755993189624688203954202247915580284561374068942542074378902856540227749140311501239009 : Int) * (302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875 : Int) = (20942136272628935859278746332807354990728180999506592713564764312045288657194675536508328579162676127535497236759124145641 : Int) * 4978106712215098354134025 * 60798379343002633108360033300203828128980933436269927318733493485026427104038865593748855969163671875 := rfl
  have hBridge23 : ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH1) = N3.frac (20942136272628935859278746332807354990728180999506592713564764312045288657194675536508328579162676127535497236759124145641) (302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875 + (20942136272628935859278746332807354990728180999506592713564764312045288657194675536508328579162676127535497236759124145641 : Int) * 1) * (302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875 : Int) = (302681762435473818376955754421341069836572099398222572566364826891085658374843958377553967104855523233183031495412513997192516 : Int) * 1 * 302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH1)) = N3.frac (302681762435473818376955754421341069836572099398222572566364826891085658374843958377553967104855523233183031495412513997192516) (302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (302681762435473818376955754421341069836572099398222572566364826891085658374843958377553967104855523233183031495412513997192516 : Int) * 302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875 = (302681762435473818376955754421341069836572099398222572566364826891085658374843958377553967104855523233183031495412513997192516 : Int) * 302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P01LogY ^ 2) * q11EdgeS001G016082P01LogH1)) = q11EdgeS001G016082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P01LogY ^ 2) 0 5 q11EdgeS001G016082P01LogH1 q11EdgeS001G016082P01LogH0 q11EdgeS001G016082P01LogH1_exact hBridge32
theorem q11EdgeS001G016082P01LogP0_exact : (q11EdgeS001G016082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P01LogP0 := by
  have hBridge1 : q11EdgeS001G016082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082P01LogP1_exact : (q11EdgeS001G016082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P01LogP1 := by
  have hBridge1 : q11EdgeS001G016082P01LogP1 = N3.frac (1033227947399072803849) (4978106712215098354134025) := rfl
  have hBridge2 : q11EdgeS001G016082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hInt4 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32143863293 : Int) * (32143863293 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 2231167118845 * 2231167118845 := rfl
  have hBridge8 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P01LogY ^ 2) = (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) := pow_two q11EdgeS001G016082P01LogY
  have hBridge10 : (q11EdgeS001G016082P01LogY ^ 2) = N3.frac (1033227947399072803849) (4978106712215098354134025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1033227947399072803849 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 1 * 4978106712215098354134025 := rfl
  have hBridge15 : (q11EdgeS001G016082P01LogP0 * (q11EdgeS001G016082P01LogY ^ 2)) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033227947399072803849 : Int) * 4978106712215098354134025 = (1033227947399072803849 : Int) * 4978106712215098354134025 := rfl
  have hBridge19 : (q11EdgeS001G016082P01LogP0 * (q11EdgeS001G016082P01LogY ^ 2)) = q11EdgeS001G016082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P01LogY ^ 2) 0 q11EdgeS001G016082P01LogP0 q11EdgeS001G016082P01LogP1 q11EdgeS001G016082P01LogP0_exact hBridge19
theorem q11EdgeS001G016082P01LogP2_exact : (q11EdgeS001G016082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P01LogP2 := by
  have hBridge1 : q11EdgeS001G016082P01LogP2 = N3.frac (1067559991286501156808131038777902429214801) (24781546438201016064955752902102766429807662700625) := rfl
  have hBridge2 : q11EdgeS001G016082P01LogP1 = N3.frac (1033227947399072803849) (4978106712215098354134025) := rfl
  have hBridge3 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hInt4 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32143863293 : Int) * (32143863293 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 2231167118845 * 2231167118845 := rfl
  have hBridge8 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P01LogY ^ 2) = (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) := pow_two q11EdgeS001G016082P01LogY
  have hBridge10 : (q11EdgeS001G016082P01LogY ^ 2) = N3.frac (1033227947399072803849) (4978106712215098354134025) := hBridge9.trans hBridge8
  have hInt11 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24781546438201016064955752902102766429807662700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1033227947399072803849 : Int) * (1033227947399072803849 : Int) * (24781546438201016064955752902102766429807662700625 : Int) = (1067559991286501156808131038777902429214801 : Int) * 4978106712215098354134025 * 4978106712215098354134025 := rfl
  have hBridge15 : (q11EdgeS001G016082P01LogP1 * (q11EdgeS001G016082P01LogY ^ 2)) = N3.frac (1067559991286501156808131038777902429214801) (24781546438201016064955752902102766429807662700625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24781546438201016064955752902102766429807662700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (24781546438201016064955752902102766429807662700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1067559991286501156808131038777902429214801 : Int) * 24781546438201016064955752902102766429807662700625 = (1067559991286501156808131038777902429214801 : Int) * 24781546438201016064955752902102766429807662700625 := rfl
  have hBridge19 : (q11EdgeS001G016082P01LogP1 * (q11EdgeS001G016082P01LogY ^ 2)) = q11EdgeS001G016082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P01LogY ^ 2) 1 q11EdgeS001G016082P01LogP1 q11EdgeS001G016082P01LogP2 q11EdgeS001G016082P01LogP1_exact hBridge19
theorem q11EdgeS001G016082P01LogP3_exact : (q11EdgeS001G016082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P01LogP3 := by
  have hBridge1 : q11EdgeS001G016082P01LogP3 = N3.frac (1103032818522323638061708331415872384870424128053245886560569049) (123365182663078641129929009543050691188172525539615767149246604264701265625) := rfl
  have hBridge2 : q11EdgeS001G016082P01LogP2 = N3.frac (1067559991286501156808131038777902429214801) (24781546438201016064955752902102766429807662700625) := rfl
  have hBridge3 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hInt4 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32143863293 : Int) * (32143863293 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 2231167118845 * 2231167118845 := rfl
  have hBridge8 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P01LogY ^ 2) = (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) := pow_two q11EdgeS001G016082P01LogY
  have hBridge10 : (q11EdgeS001G016082P01LogY ^ 2) = N3.frac (1033227947399072803849) (4978106712215098354134025) := hBridge9.trans hBridge8
  have hInt11 : (24781546438201016064955752902102766429807662700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (123365182663078641129929009543050691188172525539615767149246604264701265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1067559991286501156808131038777902429214801 : Int) * (1033227947399072803849 : Int) * (123365182663078641129929009543050691188172525539615767149246604264701265625 : Int) = (1103032818522323638061708331415872384870424128053245886560569049 : Int) * 24781546438201016064955752902102766429807662700625 * 4978106712215098354134025 := rfl
  have hBridge15 : (q11EdgeS001G016082P01LogP2 * (q11EdgeS001G016082P01LogY ^ 2)) = N3.frac (1103032818522323638061708331415872384870424128053245886560569049) (123365182663078641129929009543050691188172525539615767149246604264701265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (123365182663078641129929009543050691188172525539615767149246604264701265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (123365182663078641129929009543050691188172525539615767149246604264701265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1103032818522323638061708331415872384870424128053245886560569049 : Int) * 123365182663078641129929009543050691188172525539615767149246604264701265625 = (1103032818522323638061708331415872384870424128053245886560569049 : Int) * 123365182663078641129929009543050691188172525539615767149246604264701265625 := rfl
  have hBridge19 : (q11EdgeS001G016082P01LogP2 * (q11EdgeS001G016082P01LogY ^ 2)) = q11EdgeS001G016082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P01LogY ^ 2) 2 q11EdgeS001G016082P01LogP2 q11EdgeS001G016082P01LogP3 q11EdgeS001G016082P01LogP2_exact hBridge19
theorem q11EdgeS001G016082P01LogP4_exact : (q11EdgeS001G016082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P01LogP4 := by
  have hBridge1 : q11EdgeS001G016082P01LogP4 = N3.frac (1139684334995634425849238833821513626934637707540330957393201503565164480349397469601) (614125043868713465741010437375796243727080135719898255744782762475014415192311773674230868375390625) := rfl
  have hBridge2 : q11EdgeS001G016082P01LogP3 = N3.frac (1103032818522323638061708331415872384870424128053245886560569049) (123365182663078641129929009543050691188172525539615767149246604264701265625) := rfl
  have hBridge3 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hInt4 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32143863293 : Int) * (32143863293 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 2231167118845 * 2231167118845 := rfl
  have hBridge8 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P01LogY ^ 2) = (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) := pow_two q11EdgeS001G016082P01LogY
  have hBridge10 : (q11EdgeS001G016082P01LogY ^ 2) = N3.frac (1033227947399072803849) (4978106712215098354134025) := hBridge9.trans hBridge8
  have hInt11 : (123365182663078641129929009543050691188172525539615767149246604264701265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (614125043868713465741010437375796243727080135719898255744782762475014415192311773674230868375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1103032818522323638061708331415872384870424128053245886560569049 : Int) * (1033227947399072803849 : Int) * (614125043868713465741010437375796243727080135719898255744782762475014415192311773674230868375390625 : Int) = (1139684334995634425849238833821513626934637707540330957393201503565164480349397469601 : Int) * 123365182663078641129929009543050691188172525539615767149246604264701265625 * 4978106712215098354134025 := rfl
  have hBridge15 : (q11EdgeS001G016082P01LogP3 * (q11EdgeS001G016082P01LogY ^ 2)) = N3.frac (1139684334995634425849238833821513626934637707540330957393201503565164480349397469601) (614125043868713465741010437375796243727080135719898255744782762475014415192311773674230868375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (614125043868713465741010437375796243727080135719898255744782762475014415192311773674230868375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (614125043868713465741010437375796243727080135719898255744782762475014415192311773674230868375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1139684334995634425849238833821513626934637707540330957393201503565164480349397469601 : Int) * 614125043868713465741010437375796243727080135719898255744782762475014415192311773674230868375390625 = (1139684334995634425849238833821513626934637707540330957393201503565164480349397469601 : Int) * 614125043868713465741010437375796243727080135719898255744782762475014415192311773674230868375390625 := rfl
  have hBridge19 : (q11EdgeS001G016082P01LogP3 * (q11EdgeS001G016082P01LogY ^ 2)) = q11EdgeS001G016082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P01LogY ^ 2) 3 q11EdgeS001G016082P01LogP3 q11EdgeS001G016082P01LogP4 q11EdgeS001G016082P01LogP3_exact hBridge19
theorem q11EdgeS001G016082P01LogP5_exact : (q11EdgeS001G016082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P01LogP5 := by
  have hBridge1 : q11EdgeS001G016082P01LogP5 = N3.frac (1177553706130416634852223595280321713565806036468649811813043585702267556747122549058733250518416813294249) (3057180003022234236778752279545538004864458295123465312865164263906804172587745087899166250265417783404600969678542978515625) := rfl
  have hBridge2 : q11EdgeS001G016082P01LogP4 = N3.frac (1139684334995634425849238833821513626934637707540330957393201503565164480349397469601) (614125043868713465741010437375796243727080135719898255744782762475014415192311773674230868375390625) := rfl
  have hBridge3 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hInt4 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32143863293 : Int) * (32143863293 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 2231167118845 * 2231167118845 := rfl
  have hBridge8 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P01LogY ^ 2) = (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) := pow_two q11EdgeS001G016082P01LogY
  have hBridge10 : (q11EdgeS001G016082P01LogY ^ 2) = N3.frac (1033227947399072803849) (4978106712215098354134025) := hBridge9.trans hBridge8
  have hInt11 : (614125043868713465741010437375796243727080135719898255744782762475014415192311773674230868375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3057180003022234236778752279545538004864458295123465312865164263906804172587745087899166250265417783404600969678542978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1139684334995634425849238833821513626934637707540330957393201503565164480349397469601 : Int) * (1033227947399072803849 : Int) * (3057180003022234236778752279545538004864458295123465312865164263906804172587745087899166250265417783404600969678542978515625 : Int) = (1177553706130416634852223595280321713565806036468649811813043585702267556747122549058733250518416813294249 : Int) * 614125043868713465741010437375796243727080135719898255744782762475014415192311773674230868375390625 * 4978106712215098354134025 := rfl
  have hBridge15 : (q11EdgeS001G016082P01LogP4 * (q11EdgeS001G016082P01LogY ^ 2)) = N3.frac (1177553706130416634852223595280321713565806036468649811813043585702267556747122549058733250518416813294249) (3057180003022234236778752279545538004864458295123465312865164263906804172587745087899166250265417783404600969678542978515625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3057180003022234236778752279545538004864458295123465312865164263906804172587745087899166250265417783404600969678542978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3057180003022234236778752279545538004864458295123465312865164263906804172587745087899166250265417783404600969678542978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1177553706130416634852223595280321713565806036468649811813043585702267556747122549058733250518416813294249 : Int) * 3057180003022234236778752279545538004864458295123465312865164263906804172587745087899166250265417783404600969678542978515625 = (1177553706130416634852223595280321713565806036468649811813043585702267556747122549058733250518416813294249 : Int) * 3057180003022234236778752279545538004864458295123465312865164263906804172587745087899166250265417783404600969678542978515625 := rfl
  have hBridge19 : (q11EdgeS001G016082P01LogP4 * (q11EdgeS001G016082P01LogY ^ 2)) = q11EdgeS001G016082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P01LogY ^ 2) 4 q11EdgeS001G016082P01LogP4 q11EdgeS001G016082P01LogP5 q11EdgeS001G016082P01LogP4_exact hBridge19
theorem q11EdgeS001G016082P01LogP6_exact : (q11EdgeS001G016082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P01LogP6 := by
  have hBridge1 : q11EdgeS001G016082P01LogP6 = N3.frac (1216681398737301353071258380269473777547913209828172649666760998864209966839184071109622652369461223754849531670602486696764401) (15218968293494758926286040141429553872755113856355079246157916811714315489691389058409934807859916562860735483862944086754564758133135023476806640625) := rfl
  have hBridge2 : q11EdgeS001G016082P01LogP5 = N3.frac (1177553706130416634852223595280321713565806036468649811813043585702267556747122549058733250518416813294249) (3057180003022234236778752279545538004864458295123465312865164263906804172587745087899166250265417783404600969678542978515625) := rfl
  have hBridge3 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hInt4 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (32143863293 : Int) * (32143863293 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 2231167118845 * 2231167118845 := rfl
  have hBridge8 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P01LogY ^ 2) = (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) := pow_two q11EdgeS001G016082P01LogY
  have hBridge10 : (q11EdgeS001G016082P01LogY ^ 2) = N3.frac (1033227947399072803849) (4978106712215098354134025) := hBridge9.trans hBridge8
  have hInt11 : (3057180003022234236778752279545538004864458295123465312865164263906804172587745087899166250265417783404600969678542978515625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15218968293494758926286040141429553872755113856355079246157916811714315489691389058409934807859916562860735483862944086754564758133135023476806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1177553706130416634852223595280321713565806036468649811813043585702267556747122549058733250518416813294249 : Int) * (1033227947399072803849 : Int) * (15218968293494758926286040141429553872755113856355079246157916811714315489691389058409934807859916562860735483862944086754564758133135023476806640625 : Int) = (1216681398737301353071258380269473777547913209828172649666760998864209966839184071109622652369461223754849531670602486696764401 : Int) * 3057180003022234236778752279545538004864458295123465312865164263906804172587745087899166250265417783404600969678542978515625 * 4978106712215098354134025 := rfl
  have hBridge15 : (q11EdgeS001G016082P01LogP5 * (q11EdgeS001G016082P01LogY ^ 2)) = N3.frac (1216681398737301353071258380269473777547913209828172649666760998864209966839184071109622652369461223754849531670602486696764401) (15218968293494758926286040141429553872755113856355079246157916811714315489691389058409934807859916562860735483862944086754564758133135023476806640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15218968293494758926286040141429553872755113856355079246157916811714315489691389058409934807859916562860735483862944086754564758133135023476806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15218968293494758926286040141429553872755113856355079246157916811714315489691389058409934807859916562860735483862944086754564758133135023476806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1216681398737301353071258380269473777547913209828172649666760998864209966839184071109622652369461223754849531670602486696764401 : Int) * 15218968293494758926286040141429553872755113856355079246157916811714315489691389058409934807859916562860735483862944086754564758133135023476806640625 = (1216681398737301353071258380269473777547913209828172649666760998864209966839184071109622652369461223754849531670602486696764401 : Int) * 15218968293494758926286040141429553872755113856355079246157916811714315489691389058409934807859916562860735483862944086754564758133135023476806640625 := rfl
  have hBridge19 : (q11EdgeS001G016082P01LogP5 * (q11EdgeS001G016082P01LogY ^ 2)) = q11EdgeS001G016082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P01LogY ^ 2) 5 q11EdgeS001G016082P01LogP5 q11EdgeS001G016082P01LogP6 q11EdgeS001G016082P01LogP5_exact hBridge19
def q11EdgeS001G016082P01LogPositive : QI := ⟨((777964868207 : Rat) / 549755813888), ((48622804263 : Rat) / 34359738368)⟩
theorem q11EdgeS001G016082P01LogPositive_exact : logPos q11EdgeS001G016082P01LogArgument q11EdgeS001G016082P01LogK = q11EdgeS001G016082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082P01LogArgument q11EdgeS001G016082P01LogK q11EdgeS001G016082P01LogDown q11EdgeS001G016082P01LogUp q11EdgeS001G016082P01LogY q11EdgeS001G016082P01LogH0 q11EdgeS001G016082P01LogP6 q11EdgeS001G016082P01LogPositive
    q11EdgeS001G016082P01LogDown_exact q11EdgeS001G016082P01LogUp_exact q11EdgeS001G016082P01LogY_exact q11EdgeS001G016082P01LogH0_exact q11EdgeS001G016082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P01LogDown = N3.frac (1131655491069) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082P01LogUp = N3.frac (565827745535) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G016082P01LogY = N3.frac (32143863293) (2231167118845) := rfl
  have hBridge7 : q11EdgeS001G016082P01LogH0 = N3.frac (302681762435473818376955754421341069836572099398222572566364826891085658374843958377553967104855523233183031495412513997192516) (302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875) := rfl
  have hBridge8 : q11EdgeS001G016082P01LogP6 = N3.frac (1216681398737301353071258380269473777547913209828172649666760998864209966839184071109622652369461223754849531670602486696764401) (15218968293494758926286040141429553872755113856355079246157916811714315489691389058409934807859916562860735483862944086754564758133135023476806640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1131655491069 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1131655491068 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2231167118845 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2231167118844 rfl
  have hInt15 : (0 : Int) * 2231167118845 ≤ (32143863293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32143863293 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G016082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (675286870414233008700288259469491811572599417898155998750108841204191349445078110236605119611753086821567910243022226376028964840380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32143863293 : Int) * (302681762435473818376955754421341069836572099398222572566364826891085658374843958377553967104855523233183031495412513997192516 : Int) * (675286870414233008700288259469491811572599417898155998750108841204191349445078110236605119611753086821567910243022226376028964840380859375 : Int) = (9729361193010173151589576911629267670553139414794473939760003165550667603153884748295076798348294935323420725635853206567205220106715188 : Int) * 2231167118845 * 302660820299201189441096475675008262481581371217223065973651262126773613086186763702017458776276360557055495998175754873046875 := rfl
  have hBridge21 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogH0) = N3.frac (9729361193010173151589576911629267670553139414794473939760003165550667603153884748295076798348294935323420725635853206567205220106715188) (675286870414233008700288259469491811572599417898155998750108841204191349445078110236605119611753086821567910243022226376028964840380859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (675286870414233008700288259469491811572599417898155998750108841204191349445078110236605119611753086821567910243022226376028964840380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (675286870414233008700288259469491811572599417898155998750108841204191349445078110236605119611753086821567910243022226376028964840380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (9729361193010173151589576911629267670553139414794473939760003165550667603153884748295076798348294935323420725635853206567205220106715188 : Int) * (675286870414233008700288259469491811572599417898155998750108841204191349445078110236605119611753086821567910243022226376028964840380859375 : Int) = (19458722386020346303179153823258535341106278829588947879520006331101335206307769496590153596696589870646841451271706413134410440213430376 : Int) * 1 * 675286870414233008700288259469491811572599417898155998750108841204191349445078110236605119611753086821567910243022226376028964840380859375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogH0)) = N3.frac (19458722386020346303179153823258535341106278829588947879520006331101335206307769496590153596696589870646841451271706413134410440213430376) (675286870414233008700288259469491811572599417898155998750108841204191349445078110236605119611753086821567910243022226376028964840380859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (15218968293494758926286040141429553872755113856355079246157916811714315489691389058409934807859916562860735483862944086754564758133135023476806640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33956061639190107629669469918697394033808739125123699354931813788679817636376091823658451662177088697920082520508141948903511978055881151258108107044444580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (32143863293 : Int) * (1216681398737301353071258380269473777547913209828172649666760998864209966839184071109622652369461223754849531670602486696764401 : Int) * (33956061639190107629669469918697394033808739125123699354931813788679817636376091823658451662177088697920082520508141948903511978055881151258108107044444580078125 : Int) = (39108840552147837512866455062862573606548414974145605670889947553595293444526796097410901354580024104440367491804920239326646051173032493 : Int) * 2231167118845 * 15218968293494758926286040141429553872755113856355079246157916811714315489691389058409934807859916562860735483862944086754564758133135023476806640625 := rfl
  have hBridge31 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogP6) = N3.frac (39108840552147837512866455062862573606548414974145605670889947553595293444526796097410901354580024104440367491804920239326646051173032493) (33956061639190107629669469918697394033808739125123699354931813788679817636376091823658451662177088697920082520508141948903511978055881151258108107044444580078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2231167118845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (32143863293 : Int) * (32143863293 : Int) * (4978106712215098354134025 : Int) = (1033227947399072803849 : Int) * 2231167118845 * 2231167118845 := rfl
  have hBridge36 : (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) = N3.frac (1033227947399072803849) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G016082P01LogY ^ 2) = (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogY) := pow_two q11EdgeS001G016082P01LogY
  have hBridge38 : (q11EdgeS001G016082P01LogY ^ 2) = N3.frac (1033227947399072803849) (4978106712215098354134025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4978106712215098354134025 - (1033227947399072803849 : Int) * 1) * (4978106712215098354134025 : Int) = (4977073484267699281330176 : Int) * 1 * 4978106712215098354134025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G016082P01LogY ^ 2)) = N3.frac (4977073484267699281330176) (4978106712215098354134025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (33956061639190107629669469918697394033808739125123699354931813788679817636376091823658451662177088697920082520508141948903511978055881151258108107044444580078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4978106712215098354134025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33949013909220171855569089552359023351176360399259782886109629627944747328188863757108470192847077815164061796368004151291987532558688523185063513292800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4977073484267699281330176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (39108840552147837512866455062862573606548414974145605670889947553595293444526796097410901354580024104440367491804920239326646051173032493 : Int) * 4978106712215098354134025 * (33949013909220171855569089552359023351176360399259782886109629627944747328188863757108470192847077815164061796368004151291987532558688523185063513292800000000000 : Int) = (39108840552147837512866455062862573606548414974145605670889947553595293444526796097410901354580024104440367491804920239326646051173032493 : Int) * 33956061639190107629669469918697394033808739125123699354931813788679817636376091823658451662177088697920082520508141948903511978055881151258108107044444580078125 * (4977073484267699281330176 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogP6) / ((1 : Rat) - (q11EdgeS001G016082P01LogY ^ 2))) = N3.frac (39108840552147837512866455062862573606548414974145605670889947553595293444526796097410901354580024104440367491804920239326646051173032493) (33949013909220171855569089552359023351176360399259782886109629627944747328188863757108470192847077815164061796368004151291987532558688523185063513292800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (33949013909220171855569089552359023351176360399259782886109629627944747328188863757108470192847077815164061796368004151291987532558688523185063513292800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (16974506954610085927784544776179511675588180199629891443054814813972373664094431878554235096423538907582030898184002075645993766279344261592531756646400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (39108840552147837512866455062862573606548414974145605670889947553595293444526796097410901354580024104440367491804920239326646051173032493 : Int) * (16974506954610085927784544776179511675588180199629891443054814813972373664094431878554235096423538907582030898184002075645993766279344261592531756646400000000000 : Int) = (39108840552147837512866455062862573606548414974145605670889947553595293444526796097410901354580024104440367491804920239326646051173032493 : Int) * 1 * 33949013909220171855569089552359023351176360399259782886109629627944747328188863757108470192847077815164061796368004151291987532558688523185063513292800000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogP6) / ((1 : Rat) - (q11EdgeS001G016082P01LogY ^ 2)))) = N3.frac (39108840552147837512866455062862573606548414974145605670889947553595293444526796097410901354580024104440367491804920239326646051173032493) (16974506954610085927784544776179511675588180199629891443054814813972373664094431878554235096423538907582030898184002075645993766279344261592531756646400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G016082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G016082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G016082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G016082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((565827745535 : Int) * 1099511627776 - (1131655491069 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G016082P01LogUp - q11EdgeS001G016082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1131655491069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1131655491069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1131655491069 : Int) = (1 : Int) * 1099511627776 * (1131655491069 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G016082P01LogUp - q11EdgeS001G016082P01LogDown) / q11EdgeS001G016082P01LogDown) = N3.frac (1) (1131655491069) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (675286870414233008700288259469491811572599417898155998750108841204191349445078110236605119611753086821567910243022226376028964840380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (16974506954610085927784544776179511675588180199629891443054814813972373664094431878554235096423538907582030898184002075645993766279344261592531756646400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (560158729502132835616889977613923885294409946587786417620808888861088330915116251992289758181976783950207019640072068496317794287218360632553547969331200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((19458722386020346303179153823258535341106278829588947879520006331101335206307769496590153596696589870646841451271706413134410440213430376 : Int) * 16974506954610085927784544776179511675588180199629891443054814813972373664094431878554235096423538907582030898184002075645993766279344261592531756646400000000000 - (39108840552147837512866455062862573606548414974145605670889947553595293444526796097410901354580024104440367491804920239326646051173032493 : Int) * 675286870414233008700288259469491811572599417898155998750108841204191349445078110236605119611753086821567910243022226376028964840380859375) * (560158729502132835616889977613923885294409946587786417620808888861088330915116251992289758181976783950207019640072068496317794287218360632553547969331200000000000 : Int) = (16141248537531360644730617020687779134123766551871785178849090527267339986234484313048926837588766883935581465745869490338078033774985303121576534631422830565427 : Int) * 675286870414233008700288259469491811572599417898155998750108841204191349445078110236605119611753086821567910243022226376028964840380859375 * 16974506954610085927784544776179511675588180199629891443054814813972373664094431878554235096423538907582030898184002075645993766279344261592531756646400000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogP6) / ((1 : Rat) - (q11EdgeS001G016082P01LogY ^ 2))))) = N3.frac (16141248537531360644730617020687779134123766551871785178849090527267339986234484313048926837588766883935581465745869490338078033774985303121576534631422830565427) (560158729502132835616889977613923885294409946587786417620808888861088330915116251992289758181976783950207019640072068496317794287218360632553547969331200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G016082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (560158729502132835616889977613923885294409946587786417620808888861088330915116251992289758181976783950207019640072068496317794287218360632553547969331200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5470300092794265972821191187635975442328222134646351734578211805284065731592932148362204669745867030763740426172578793909353459836116803052280741888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((16141248537531360644730617020687779134123766551871785178849090527267339986234484313048926837588766883935581465745869490338078033774985303121576534631422830565427 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 560158729502132835616889977613923885294409946587786417620808888861088330915116251992289758181976783950207019640072068496317794287218360632553547969331200000000000) * (5470300092794265972821191187635975442328222134646351734578211805284065731592932148362204669745867030763740426172578793909353459836116803052280741888000000000000000000000 : Int) = (7741075552523635008385186208293621405855476969450700470471309470008286573222323472319967725192608386836916884654350256908674001508650285460112034255684520347793443565467 : Int) * 560158729502132835616889977613923885294409946587786417620808888861088330915116251992289758181976783950207019640072068496317794287218360632553547969331200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogP6) / ((1 : Rat) - (q11EdgeS001G016082P01LogY ^ 2))))) + ((q11EdgeS001G016082P01LogK : Rat) * L2.lo)) = N3.frac (7741075552523635008385186208293621405855476969450700470471309470008286573222323472319967725192608386836916884654350256908674001508650285460112034255684520347793443565467) (5470300092794265972821191187635975442328222134646351734578211805284065731592932148362204669745867030763740426172578793909353459836116803052280741888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (675286870414233008700288259469491811572599417898155998750108841204191349445078110236605119611753086821567910243022226376028964840380859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (16974506954610085927784544776179511675588180199629891443054814813972373664094431878554235096423538907582030898184002075645993766279344261592531756646400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (112031745900426567123377995522784777058881989317557283524161777772217666183023250398457951636395356790041403928014413699263558857443672126510709593866240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((19458722386020346303179153823258535341106278829588947879520006331101335206307769496590153596696589870646841451271706413134410440213430376 : Int) * 16974506954610085927784544776179511675588180199629891443054814813972373664094431878554235096423538907582030898184002075645993766279344261592531756646400000000000 + (39108840552147837512866455062862573606548414974145605670889947553595293444526796097410901354580024104440367491804920239326646051173032493 : Int) * 675286870414233008700288259469491811572599417898155998750108841204191349445078110236605119611753086821567910243022226376028964840380859375) * (112031745900426567123377995522784777058881989317557283524161777772217666183023250398457951636395356790041403928014413699263558857443672126510709593866240000000000 : Int) = (3228249707506272128946639640832844178279923147581186821741424544531126719241752609917492825391221130495602117047054354385794219605888885571474418654160050141993 : Int) * 675286870414233008700288259469491811572599417898155998750108841204191349445078110236605119611753086821567910243022226376028964840380859375 * 16974506954610085927784544776179511675588180199629891443054814813972373664094431878554235096423538907582030898184002075645993766279344261592531756646400000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogP6) / ((1 : Rat) - (q11EdgeS001G016082P01LogY ^ 2))))) = N3.frac (3228249707506272128946639640832844178279923147581186821741424544531126719241752609917492825391221130495602117047054354385794219605888885571474418654160050141993) (112031745900426567123377995522784777058881989317557283524161777772217666183023250398457951636395356790041403928014413699263558857443672126510709593866240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (112031745900426567123377995522784777058881989317557283524161777772217666183023250398457951636395356790041403928014413699263558857443672126510709593866240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1131655491069 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (112031745900426567123377995522784777058881989317557283524161777772217666183023250398457951636395356790041403928014413699263558857443672126510709593866240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((3228249707506272128946639640832844178279923147581186821741424544531126719241752609917492825391221130495602117047054354385794219605888885571474418654160050141993 : Int) * 1131655491069 + (1 : Int) * 112031745900426567123377995522784777058881989317557283524161777772217666183023250398457951636395356790041403928014413699263558857443672126510709593866240000000000) * (112031745900426567123377995522784777058881989317557283524161777772217666183023250398457951636395356790041403928014413699263558857443672126510709593866240000000000 : Int) = (3228249707605270231093961522272124700185219519308345736457796753967728211701697880667110941030916552304195959398010992659905157188349574717950609415120050141993 : Int) * 112031745900426567123377995522784777058881989317557283524161777772217666183023250398457951636395356790041403928014413699263558857443672126510709593866240000000000 * 1131655491069 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogP6) / ((1 : Rat) - (q11EdgeS001G016082P01LogY ^ 2))))) + ((q11EdgeS001G016082P01LogUp - q11EdgeS001G016082P01LogDown) / q11EdgeS001G016082P01LogDown)) = N3.frac (3228249707605270231093961522272124700185219519308345736457796753967728211701697880667110941030916552304195959398010992659905157188349574717950609415120050141993) (112031745900426567123377995522784777058881989317557283524161777772217666183023250398457951636395356790041403928014413699263558857443672126510709593866240000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G016082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (112031745900426567123377995522784777058881989317557283524161777772217666183023250398457951636395356790041403928014413699263558857443672126510709593866240000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5470300092794265972821191187635975442328222134646351734578211805284065731592932148362204669745867030763740426172578793909353459836116803052280741888000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((3228249707605270231093961522272124700185219519308345736457796753967728211701697880667110941030916552304195959398010992659905157188349574717950609415120050141993 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 112031745900426567123377995522784777058881989317557283524161777772217666183023250398457951636395356790041403928014413699263558857443672126510709593866240000000000) * (5470300092794265972821191187635975442328222134646351734578211805284065731592932148362204669745867030763740426172578793909353459836116803052280741888000000000000000000000 : Int) = (7741075552528468900102564216591249433570673365934077338381746121724564638725405726890366206924991671813186199572398489729590620565748983775159027429694424072497008955493 : Int) * 112031745900426567123377995522784777058881989317557283524161777772217666183023250398457951636395356790041403928014413699263558857443672126510709593866240000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogP6) / ((1 : Rat) - (q11EdgeS001G016082P01LogY ^ 2))))) + ((q11EdgeS001G016082P01LogUp - q11EdgeS001G016082P01LogDown) / q11EdgeS001G016082P01LogDown)) + ((q11EdgeS001G016082P01LogK : Rat) * L2.hi)) = N3.frac (7741075552528468900102564216591249433570673365934077338381746121724564638725405726890366206924991671813186199572398489729590620565748983775159027429694424072497008955493) (5470300092794265972821191187635975442328222134646351734578211805284065731592932148362204669745867030763740426172578793909353459836116803052280741888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5470300092794265972821191187635975442328222134646351734578211805284065731592932148362204669745867030763740426172578793909353459836116803052280741888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1555929736414 : Int) * 5470300092794265972821191187635975442328222134646351734578211805284065731592932148362204669745867030763740426172578793909353459836116803052280741888000000000000000000000 ≤ (7741075552523635008385186208293621405855476969450700470471309470008286573222323472319967725192608386836916884654350256908674001508650285460112034255684520347793443565467 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5398516959810204553842177544505296052080627382309713611955536180720904644748339036701880992248505292106936411273583800539402100523322516470150839096162784487014391611392 rfl
  have hInt114 : (7741075552523635008385186208293621405855476969450700470471309470008286573222323472319967725192608386836916884654350256908674001508650285460112034255684520347793443565467 : Int) * 1099511627776 < ((1555929736414 : Int)+1) * 5470300092794265972821191187635975442328222134646351734578211805284065731592932148362204669745867030763740426172578793909353459836116803052280741888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71783132984061418979013643130679390247594752336638122622675624563161086844593111660323677497361738656804014898994993369951359312794286582129902791837215512985608388607 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogP6) / ((1 : Rat) - (q11EdgeS001G016082P01LogY ^ 2))))) + ((q11EdgeS001G016082P01LogK : Rat) * L2.lo))) = N3.frac (1555929736414) 1099511627776 := root129_rdn_cert (1555929736414 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5470300092794265972821191187635975442328222134646351734578211805284065731592932148362204669745867030763740426172578793909353459836116803052280741888000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1555929736416 : Int)-1) * 5470300092794265972821191187635975442328222134646351734578211805284065731592932148362204669745867030763740426172578793909353459836116803052280741888000000000000000000000 < (7741075552528468900102564216591249433570673365934077338381746121724564638725405726890366206924991671813186199572398489729590620565748983775159027429694424072497008955493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5243137017683156631050813789765352638719587409132104584873404292975160981074257122871422398694598238646768494907265126471140712955273652107860158702025349545357966573567 rfl
  have hInt118 : (7741075552528468900102564216591249433570673365934077338381746121724564638725405726890366206924991671813186199572398489729590620565748983775159027429694424072497008955493 : Int) * 1099511627776 ≤ (1555929736416 : Int) * 5470300092794265972821191187635975442328222134646351734578211805284065731592932148362204669745867030763740426172578793909353459836116803052280741888000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 227163075111109341770377397870622803608634725514247149704807512308904750518675025490782271051268792116971931265313667438212746880843150944420583185974650454642033426432 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogP6) / ((1 : Rat) - (q11EdgeS001G016082P01LogY ^ 2))))) + ((q11EdgeS001G016082P01LogUp - q11EdgeS001G016082P01LogDown) / q11EdgeS001G016082P01LogDown)) + ((q11EdgeS001G016082P01LogK : Rat) * L2.hi))) = N3.frac (1555929736416) 1099511627776 := root129_rup_cert (1555929736416 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G016082P01LogPositive.lo = N3.frac (777964868207) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G016082P01LogPositive.hi = N3.frac (48622804263) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1555929736414 : Int) * 549755813888 = (777964868207 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogH0)) - ((2 : Rat) * ((q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogP6) / ((1 : Rat) - (q11EdgeS001G016082P01LogY ^ 2))))) + ((q11EdgeS001G016082P01LogK : Rat) * L2.lo))) = q11EdgeS001G016082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1555929736416 : Int) * 34359738368 = (48622804263 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogH0)) + ((2 : Rat) * ((q11EdgeS001G016082P01LogY * q11EdgeS001G016082P01LogP6) / ((1 : Rat) - (q11EdgeS001G016082P01LogY ^ 2))))) + ((q11EdgeS001G016082P01LogUp - q11EdgeS001G016082P01LogDown) / q11EdgeS001G016082P01LogDown)) + ((q11EdgeS001G016082P01LogK : Rat) * L2.hi))) = q11EdgeS001G016082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G016082P01LogValue : QI := ⟨((777964868207 : Rat) / 549755813888), ((48622804263 : Rat) / 34359738368)⟩
theorem q11EdgeS001G016082P01LogValue_exact : logI q11EdgeS001G016082P01LogArgument = q11EdgeS001G016082P01LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082P01LogArgument q11EdgeS001G016082P01LogK q11EdgeS001G016082P01LogPositive q11EdgeS001G016082P01LogValue q11EdgeS001G016082P01LogK_exact q11EdgeS001G016082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P01LogArgument = N3.frac (6305595669836427973754849665341792536609) (1531622435836251348985405970691006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1531622435836251348985405970691006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1531622435836251348985405970691006249999 rfl
  have hInt7 : (0 : Int) * 1531622435836251348985405970691006250000 < (6305595669836427973754849665341792536609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6305595669836427973754849665341792536608 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P01LogPositive.lo = N3.frac (777964868207) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G016082P01LogPositive.hi = N3.frac (48622804263) (34359738368) := rfl
  have hBridge11 : q11EdgeS001G016082P01LogValue.lo = N3.frac (777964868207) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G016082P01LogValue.hi = N3.frac (48622804263) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (777964868207 : Int) * 549755813888 = (777964868207 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G016082P01LogPositive.lo = q11EdgeS001G016082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48622804263 : Int) * 34359738368 = (48622804263 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS001G016082P01LogPositive.hi = q11EdgeS001G016082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082P01AtanMagnitude : Rat := ((79312987543451221103 : Rat) / 3878875709375000000)
def q11EdgeS001G016082P01AtanReduced : Rat := ((3878875709375000000 : Rat) / 79312987543451221103)
def q11EdgeS001G016082P01AtanRatio : Rat := ((3878875709375000000 : Rat) / 79312987543451221103)
def q11EdgeS001G016082P01AtanDown : Rat := ((13443160689 : Rat) / 274877906944)
def q11EdgeS001G016082P01AtanUp : Rat := ((53772642757 : Rat) / 1099511627776)
def q11EdgeS001G016082P01AtanIndex : Nat := 0
theorem q11EdgeS001G016082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082P01AtanArgument = q11EdgeS001G016082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082P01AtanArgument = N3.frac (79312987543451221103) (3878875709375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3878875709375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3878875709374999999 rfl
  have hInt5 : (0 : Int) * 3878875709375000000 ≤ (79312987543451221103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79312987543451221103 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082P01AtanMagnitude = N3.frac (79312987543451221103) (3878875709375000000) := rfl
  have hInt8 : (3878875709375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3878875709375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79312987543451221103 : Int) * 3878875709375000000 = (79312987543451221103 : Int) * 3878875709375000000 := rfl
  have hBridge11 : q11EdgeS001G016082P01AtanArgument = q11EdgeS001G016082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082P01AtanMagnitude = q11EdgeS001G016082P01AtanReduced := by
  have hBridge1 : q11EdgeS001G016082P01AtanMagnitude = N3.frac (79312987543451221103) (3878875709375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3878875709375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3878875709374999999 rfl
  have hInt5 : (1 : Int) * 3878875709375000000 < (79312987543451221103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75434111834076221102 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3878875709375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (79312987543451221103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (79312987543451221103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3878875709375000000 * (79312987543451221103 : Int) = (3878875709375000000 : Int) * 1 * (79312987543451221103 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082P01AtanMagnitude) = N3.frac (3878875709375000000) (79312987543451221103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082P01AtanReduced = N3.frac (3878875709375000000) (79312987543451221103) := rfl
  have hInt14 : (79312987543451221103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79312987543451221103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3878875709375000000 : Int) * 79312987543451221103 = (3878875709375000000 : Int) * 79312987543451221103 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082P01AtanMagnitude) = q11EdgeS001G016082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082P01AtanIndex_exact : atIdx q11EdgeS001G016082P01AtanReduced = q11EdgeS001G016082P01AtanIndex := by
  have hBridge1 : q11EdgeS001G016082P01AtanReduced = N3.frac (3878875709375000000) (79312987543451221103) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (79312987543451221103 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79312987543451221102 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3878875709375000000 : Int) * 8 < (1 : Int) * 79312987543451221103 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48281981868451221102 rfl
  have hBridge13 : q11EdgeS001G016082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G016082P01AtanIndex]
theorem q11EdgeS001G016082P01AtanRatio_exact : (q11EdgeS001G016082P01AtanReduced - (q11EdgeS001G016082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082P01AtanReduced * ((q11EdgeS001G016082P01AtanIndex : Rat) / 4)) = q11EdgeS001G016082P01AtanRatio := by
  have hBridge1 : q11EdgeS001G016082P01AtanReduced = N3.frac (3878875709375000000) (79312987543451221103) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G016082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G016082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G016082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (79312987543451221103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79312987543451221103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3878875709375000000 : Int) * 1 - (0 : Int) * 79312987543451221103) * (79312987543451221103 : Int) = (3878875709375000000 : Int) * 79312987543451221103 * 1 := rfl
  have hBridge16 : (q11EdgeS001G016082P01AtanReduced - ((q11EdgeS001G016082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (3878875709375000000) (79312987543451221103) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (79312987543451221103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3878875709375000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 79312987543451221103 * 1 := rfl
  have hBridge22 : (q11EdgeS001G016082P01AtanReduced * ((q11EdgeS001G016082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082P01AtanReduced * ((q11EdgeS001G016082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (79312987543451221103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79312987543451221103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3878875709375000000 : Int) * 1 * (79312987543451221103 : Int) = (3878875709375000000 : Int) * 79312987543451221103 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P01AtanReduced - ((q11EdgeS001G016082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P01AtanReduced * ((q11EdgeS001G016082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3878875709375000000) (79312987543451221103) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082P01AtanRatio = N3.frac (3878875709375000000) (79312987543451221103) := rfl
  have hInt35 : (79312987543451221103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (79312987543451221103 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3878875709375000000 : Int) * 79312987543451221103 = (3878875709375000000 : Int) * 79312987543451221103 := rfl
  have hBridge38 : ((q11EdgeS001G016082P01AtanReduced - ((q11EdgeS001G016082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P01AtanReduced * ((q11EdgeS001G016082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082P01AtanDown_exact : rdn q11EdgeS001G016082P01AtanRatio = q11EdgeS001G016082P01AtanDown := by
  have hBridge1 : q11EdgeS001G016082P01AtanRatio = N3.frac (3878875709375000000) (79312987543451221103) := rfl
  have hInt2 : 0 < (79312987543451221103 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (53772642756 : Int) * 79312987543451221103 ≤ (3878875709375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70612413916412720132 rfl
  have hInt4 : (3878875709375000000 : Int) * 1099511627776 < ((53772642756 : Int)+1) * 79312987543451221103 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8700573627038500970 rfl
  have hBridge5 : (rdn q11EdgeS001G016082P01AtanRatio) = N3.frac (53772642756) 1099511627776 := root129_rdn_cert (53772642756 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53772642756 : Int) * 274877906944 = (13443160689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082P01AtanRatio) = q11EdgeS001G016082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082P01AtanUp_exact : rup q11EdgeS001G016082P01AtanRatio = q11EdgeS001G016082P01AtanUp := by
  have hBridge1 : q11EdgeS001G016082P01AtanRatio = N3.frac (3878875709375000000) (79312987543451221103) := rfl
  have hInt2 : 0 < (79312987543451221103 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((53772642757 : Int)-1) * 79312987543451221103 < (3878875709375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 70612413916412720131 rfl
  have hInt4 : (3878875709375000000 : Int) * 1099511627776 ≤ (53772642757 : Int) * 79312987543451221103 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8700573627038500971 rfl
  have hBridge5 : (rup q11EdgeS001G016082P01AtanRatio) = N3.frac (53772642757) 1099511627776 := root129_rup_cert (53772642757 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P01AtanUp = N3.frac (53772642757) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (53772642757 : Int) * 1099511627776 = (53772642757 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082P01AtanRatio) = q11EdgeS001G016082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082P01AtanH0 : Rat := ((135336566135479153840781858405773236411699642577307749478776313932641543149051626880376984003889829756186899539821851 : Rat) / (55 * 2 ^ 380))
def q11EdgeS001G016082P01AtanH1 : Rat := ((1790023543873932956258730172193544494299171567336259873797281442813082740868654127010160789647 : Rat) / (165 * 2 ^ 304))
def q11EdgeS001G016082P01AtanH2 : Rat := ((4736859287558165009967255966456103080486923022222213340021750349564891 : Rat) / (55 * 2 ^ 228))
def q11EdgeS001G016082P01AtanH3 : Rat := ((62682303471747181554374894057232428890211003975 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G016082P01AtanH4 : Rat := ((829510033861265083018007 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G016082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P01AtanP1 : Rat := ((180718569310274954721 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G016082P01AtanP2 : Rat := ((32659201293552652723708376025118600187841 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G016082P01AtanP3 : Rat := ((5902124132587116528963604041651395175631872351466268369747361 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G016082P01AtanP4 : Rat := ((1066623429132791264946738557101989462074054878333306107966354187828605920484241281 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G016082P01AtanP5 : Rat := ((192758660105697484555409015284289942920547622963910708994374745567036162234809302639847378856314037601 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G016082P01AtanP6 : Rat := ((34835069276467222692129034546429135698661306100698070188890408118930500434844619868536207231962160734858283750606966464321 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G016082P01AtanH6_exact : hsum (-q11EdgeS001G016082P01AtanDown ^ 2) 6 0 = q11EdgeS001G016082P01AtanH6 := by
  have hBridge1 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13443160689 : Int) * (13443160689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (180718569310274954721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01AtanDown ^ 2) = (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) := pow_two q11EdgeS001G016082P01AtanDown
  have hBridge8 : (q11EdgeS001G016082P01AtanDown ^ 2) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P01AtanDown ^ 2)) = N3.frac (-180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082P01AtanH5_exact : hsum (-q11EdgeS001G016082P01AtanDown ^ 2) 5 1 = q11EdgeS001G016082P01AtanH5 := by
  have hBridge1 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13443160689 : Int) * (13443160689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (180718569310274954721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01AtanDown ^ 2) = (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) := pow_two q11EdgeS001G016082P01AtanDown
  have hBridge8 : (q11EdgeS001G016082P01AtanDown ^ 2) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P01AtanDown ^ 2)) = N3.frac (-180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-180718569310274954721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH6)) = q11EdgeS001G016082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P01AtanDown ^ 2) 5 0 q11EdgeS001G016082P01AtanH6 q11EdgeS001G016082P01AtanH5 q11EdgeS001G016082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_60a72afb5d40b1a6 : q11EdgeS001G016082P01AtanH4 = N3.frac (829510033861265083018007) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P01AtanH4_exact : hsum (-q11EdgeS001G016082P01AtanDown ^ 2) 4 2 = q11EdgeS001G016082P01AtanH4 := by
  have hBridge1 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13443160689 : Int) * (13443160689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (180718569310274954721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01AtanDown ^ 2) = (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) := pow_two q11EdgeS001G016082P01AtanDown
  have hBridge8 : (q11EdgeS001G016082P01AtanDown ^ 2) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P01AtanDown ^ 2)) = N3.frac (-180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P01AtanH4 = N3.frac (829510033861265083018007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_60a72afb5d40b1a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-180718569310274954721 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-180718569310274954721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH5) = N3.frac (-180718569310274954721) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-180718569310274954721 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829510033861265083018007 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH5)) = N3.frac (829510033861265083018007) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829510033861265083018007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829510033861265083018007 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH5)) = q11EdgeS001G016082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P01AtanDown ^ 2) 4 1 q11EdgeS001G016082P01AtanH5 q11EdgeS001G016082P01AtanH4 q11EdgeS001G016082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f8734a928cc34493 : q11EdgeS001G016082P01AtanH3 = N3.frac (62682303471747181554374894057232428890211003975) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P01AtanH3_exact : hsum (-q11EdgeS001G016082P01AtanDown ^ 2) 3 3 = q11EdgeS001G016082P01AtanH3 := by
  have hBridge1 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13443160689 : Int) * (13443160689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (180718569310274954721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01AtanDown ^ 2) = (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) := pow_two q11EdgeS001G016082P01AtanDown
  have hBridge8 : (q11EdgeS001G016082P01AtanDown ^ 2) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P01AtanDown ^ 2)) = N3.frac (-180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P01AtanH3 = N3.frac (62682303471747181554374894057232428890211003975) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f8734a928cc34493
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P01AtanH4 = N3.frac (829510033861265083018007) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_60a72afb5d40b1a6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-180718569310274954721 : Int) * (829510033861265083018007 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-16656429616436173169955514077908158661406783 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH4) = N3.frac (-16656429616436173169955514077908158661406783) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-16656429616436173169955514077908158661406783 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62682303471747181554374894057232428890211003975 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH4)) = N3.frac (62682303471747181554374894057232428890211003975) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62682303471747181554374894057232428890211003975 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62682303471747181554374894057232428890211003975 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH4)) = q11EdgeS001G016082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P01AtanDown ^ 2) 3 2 q11EdgeS001G016082P01AtanH4 q11EdgeS001G016082P01AtanH3 q11EdgeS001G016082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bd67efa7b5f713ce : q11EdgeS001G016082P01AtanH2 = N3.frac (4736859287558165009967255966456103080486923022222213340021750349564891) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P01AtanH2_exact : hsum (-q11EdgeS001G016082P01AtanDown ^ 2) 2 4 = q11EdgeS001G016082P01AtanH2 := by
  have hBridge1 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13443160689 : Int) * (13443160689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (180718569310274954721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01AtanDown ^ 2) = (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) := pow_two q11EdgeS001G016082P01AtanDown
  have hBridge8 : (q11EdgeS001G016082P01AtanDown ^ 2) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P01AtanDown ^ 2)) = N3.frac (-180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P01AtanH2 = N3.frac (4736859287558165009967255966456103080486923022222213340021750349564891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bd67efa7b5f713ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P01AtanH3 = N3.frac (62682303471747181554374894057232428890211003975) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f8734a928cc34493
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-180718569310274954721 : Int) * (62682303471747181554374894057232428890211003975 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-1618265172069518778827737771870383614642879228985483330497010859425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH3) = N3.frac (-1618265172069518778827737771870383614642879228985483330497010859425) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-1618265172069518778827737771870383614642879228985483330497010859425 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4736859287558165009967255966456103080486923022222213340021750349564891 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH3)) = N3.frac (4736859287558165009967255966456103080486923022222213340021750349564891) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4736859287558165009967255966456103080486923022222213340021750349564891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4736859287558165009967255966456103080486923022222213340021750349564891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH3)) = q11EdgeS001G016082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P01AtanDown ^ 2) 2 3 q11EdgeS001G016082P01AtanH3 q11EdgeS001G016082P01AtanH2 q11EdgeS001G016082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1bf8ca741e47c9a2 : q11EdgeS001G016082P01AtanH1 = N3.frac (1790023543873932956258730172193544494299171567336259873797281442813082740868654127010160789647) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P01AtanH1_exact : hsum (-q11EdgeS001G016082P01AtanDown ^ 2) 1 5 = q11EdgeS001G016082P01AtanH1 := by
  have hBridge1 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13443160689 : Int) * (13443160689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (180718569310274954721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01AtanDown ^ 2) = (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) := pow_two q11EdgeS001G016082P01AtanDown
  have hBridge8 : (q11EdgeS001G016082P01AtanDown ^ 2) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P01AtanDown ^ 2)) = N3.frac (-180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P01AtanH1 = N3.frac (1790023543873932956258730172193544494299171567336259873797281442813082740868654127010160789647) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1bf8ca741e47c9a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P01AtanH2 = N3.frac (4736859287558165009967255966456103080486923022222213340021750349564891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_bd67efa7b5f713ce
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-180718569310274954721 : Int) * (4736859287558165009967255966456103080486923022222213340021750349564891 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-856038433471599885834011202236095808706873029921342254174050872924267641027391477076300411 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH2) = N3.frac (-856038433471599885834011202236095808706873029921342254174050872924267641027391477076300411) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-856038433471599885834011202236095808706873029921342254174050872924267641027391477076300411 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1790023543873932956258730172193544494299171567336259873797281442813082740868654127010160789647 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH2)) = N3.frac (1790023543873932956258730172193544494299171567336259873797281442813082740868654127010160789647) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1790023543873932956258730172193544494299171567336259873797281442813082740868654127010160789647 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1790023543873932956258730172193544494299171567336259873797281442813082740868654127010160789647 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH2)) = q11EdgeS001G016082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P01AtanDown ^ 2) 1 4 q11EdgeS001G016082P01AtanH2 q11EdgeS001G016082P01AtanH1 q11EdgeS001G016082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f5a5fede9efff136 : q11EdgeS001G016082P01AtanH0 = N3.frac (135336566135479153840781858405773236411699642577307749478776313932641543149051626880376984003889829756186899539821851) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P01AtanH0_exact : hsum (-q11EdgeS001G016082P01AtanDown ^ 2) 0 6 = q11EdgeS001G016082P01AtanH0 := by
  have hBridge1 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13443160689 : Int) * (13443160689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (180718569310274954721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P01AtanDown ^ 2) = (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) := pow_two q11EdgeS001G016082P01AtanDown
  have hBridge8 : (q11EdgeS001G016082P01AtanDown ^ 2) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P01AtanDown ^ 2)) = N3.frac (-180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P01AtanH0 = N3.frac (135336566135479153840781858405773236411699642577307749478776313932641543149051626880376984003889829756186899539821851) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f5a5fede9efff136
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P01AtanH1 = N3.frac (1790023543873932956258730172193544494299171567336259873797281442813082740868654127010160789647) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_1bf8ca741e47c9a2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-180718569310274954721 : Int) * (1790023543873932956258730172193544494299171567336259873797281442813082740868654127010160789647 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-107830164626868451427341938470436043261961164917223442295944644453125440470034596359556247277067759085884176857829 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH1) = N3.frac (-107830164626868451427341938470436043261961164917223442295944644453125440470034596359556247277067759085884176857829) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-107830164626868451427341938470436043261961164917223442295944644453125440470034596359556247277067759085884176857829 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135336566135479153840781858405773236411699642577307749478776313932641543149051626880376984003889829756186899539821851 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH1)) = N3.frac (135336566135479153840781858405773236411699642577307749478776313932641543149051626880376984003889829756186899539821851) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135336566135479153840781858405773236411699642577307749478776313932641543149051626880376984003889829756186899539821851 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135336566135479153840781858405773236411699642577307749478776313932641543149051626880376984003889829756186899539821851 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P01AtanDown ^ 2)) * q11EdgeS001G016082P01AtanH1)) = q11EdgeS001G016082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P01AtanDown ^ 2) 0 5 q11EdgeS001G016082P01AtanH1 q11EdgeS001G016082P01AtanH0 q11EdgeS001G016082P01AtanH1_exact hBridge33
theorem q11EdgeS001G016082P01AtanP0_exact : (q11EdgeS001G016082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P01AtanP0 := by
  have hBridge1 : q11EdgeS001G016082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2e3b45b7bb64d902 : q11EdgeS001G016082P01AtanP1 = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P01AtanP1_exact : (q11EdgeS001G016082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P01AtanP1 := by
  have hBridge1 : q11EdgeS001G016082P01AtanP1 = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2e3b45b7bb64d902
  have hBridge2 : q11EdgeS001G016082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13443160689 : Int) * (13443160689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (180718569310274954721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P01AtanDown ^ 2) = (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) := pow_two q11EdgeS001G016082P01AtanDown
  have hBridge10 : (q11EdgeS001G016082P01AtanDown ^ 2) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (180718569310274954721 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (180718569310274954721 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P01AtanP0 * (q11EdgeS001G016082P01AtanDown ^ 2)) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (180718569310274954721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (180718569310274954721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P01AtanP0 * (q11EdgeS001G016082P01AtanDown ^ 2)) = q11EdgeS001G016082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P01AtanDown ^ 2) 0 q11EdgeS001G016082P01AtanP0 q11EdgeS001G016082P01AtanP1 q11EdgeS001G016082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b02386147eaba3fe : q11EdgeS001G016082P01AtanP2 = N3.frac (32659201293552652723708376025118600187841) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P01AtanP2_exact : (q11EdgeS001G016082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P01AtanP2 := by
  have hBridge1 : q11EdgeS001G016082P01AtanP2 = N3.frac (32659201293552652723708376025118600187841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b02386147eaba3fe
  have hBridge2 : q11EdgeS001G016082P01AtanP1 = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2e3b45b7bb64d902
  have hBridge3 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13443160689 : Int) * (13443160689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (180718569310274954721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P01AtanDown ^ 2) = (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) := pow_two q11EdgeS001G016082P01AtanDown
  have hBridge10 : (q11EdgeS001G016082P01AtanDown ^ 2) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (180718569310274954721 : Int) * (180718569310274954721 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (32659201293552652723708376025118600187841 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P01AtanP1 * (q11EdgeS001G016082P01AtanDown ^ 2)) = N3.frac (32659201293552652723708376025118600187841) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32659201293552652723708376025118600187841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (32659201293552652723708376025118600187841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P01AtanP1 * (q11EdgeS001G016082P01AtanDown ^ 2)) = q11EdgeS001G016082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P01AtanDown ^ 2) 1 q11EdgeS001G016082P01AtanP1 q11EdgeS001G016082P01AtanP2 q11EdgeS001G016082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e2b96de1e21bc508 : q11EdgeS001G016082P01AtanP3 = N3.frac (5902124132587116528963604041651395175631872351466268369747361) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P01AtanP3_exact : (q11EdgeS001G016082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P01AtanP3 := by
  have hBridge1 : q11EdgeS001G016082P01AtanP3 = N3.frac (5902124132587116528963604041651395175631872351466268369747361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e2b96de1e21bc508
  have hBridge2 : q11EdgeS001G016082P01AtanP2 = N3.frac (32659201293552652723708376025118600187841) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b02386147eaba3fe
  have hBridge3 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13443160689 : Int) * (13443160689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (180718569310274954721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P01AtanDown ^ 2) = (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) := pow_two q11EdgeS001G016082P01AtanDown
  have hBridge10 : (q11EdgeS001G016082P01AtanDown ^ 2) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32659201293552652723708376025118600187841 : Int) * (180718569310274954721 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (5902124132587116528963604041651395175631872351466268369747361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P01AtanP2 * (q11EdgeS001G016082P01AtanDown ^ 2)) = N3.frac (5902124132587116528963604041651395175631872351466268369747361) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5902124132587116528963604041651395175631872351466268369747361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (5902124132587116528963604041651395175631872351466268369747361 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P01AtanP2 * (q11EdgeS001G016082P01AtanDown ^ 2)) = q11EdgeS001G016082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P01AtanDown ^ 2) 2 q11EdgeS001G016082P01AtanP2 q11EdgeS001G016082P01AtanP3 q11EdgeS001G016082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_9bd7ce58938abeea : q11EdgeS001G016082P01AtanP4 = N3.frac (1066623429132791264946738557101989462074054878333306107966354187828605920484241281) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P01AtanP4_exact : (q11EdgeS001G016082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P01AtanP4 := by
  have hBridge1 : q11EdgeS001G016082P01AtanP4 = N3.frac (1066623429132791264946738557101989462074054878333306107966354187828605920484241281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9bd7ce58938abeea
  have hBridge2 : q11EdgeS001G016082P01AtanP3 = N3.frac (5902124132587116528963604041651395175631872351466268369747361) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e2b96de1e21bc508
  have hBridge3 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13443160689 : Int) * (13443160689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (180718569310274954721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P01AtanDown ^ 2) = (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) := pow_two q11EdgeS001G016082P01AtanDown
  have hBridge10 : (q11EdgeS001G016082P01AtanDown ^ 2) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5902124132587116528963604041651395175631872351466268369747361 : Int) * (180718569310274954721 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1066623429132791264946738557101989462074054878333306107966354187828605920484241281 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P01AtanP3 * (q11EdgeS001G016082P01AtanDown ^ 2)) = N3.frac (1066623429132791264946738557101989462074054878333306107966354187828605920484241281) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1066623429132791264946738557101989462074054878333306107966354187828605920484241281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1066623429132791264946738557101989462074054878333306107966354187828605920484241281 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P01AtanP3 * (q11EdgeS001G016082P01AtanDown ^ 2)) = q11EdgeS001G016082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P01AtanDown ^ 2) 3 q11EdgeS001G016082P01AtanP3 q11EdgeS001G016082P01AtanP4 q11EdgeS001G016082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ecb962d8bdc36e31 : q11EdgeS001G016082P01AtanP5 = N3.frac (192758660105697484555409015284289942920547622963910708994374745567036162234809302639847378856314037601) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P01AtanP5_exact : (q11EdgeS001G016082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P01AtanP5 := by
  have hBridge1 : q11EdgeS001G016082P01AtanP5 = N3.frac (192758660105697484555409015284289942920547622963910708994374745567036162234809302639847378856314037601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ecb962d8bdc36e31
  have hBridge2 : q11EdgeS001G016082P01AtanP4 = N3.frac (1066623429132791264946738557101989462074054878333306107966354187828605920484241281) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_9bd7ce58938abeea
  have hBridge3 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13443160689 : Int) * (13443160689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (180718569310274954721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P01AtanDown ^ 2) = (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) := pow_two q11EdgeS001G016082P01AtanDown
  have hBridge10 : (q11EdgeS001G016082P01AtanDown ^ 2) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1066623429132791264946738557101989462074054878333306107966354187828605920484241281 : Int) * (180718569310274954721 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (192758660105697484555409015284289942920547622963910708994374745567036162234809302639847378856314037601 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P01AtanP4 * (q11EdgeS001G016082P01AtanDown ^ 2)) = N3.frac (192758660105697484555409015284289942920547622963910708994374745567036162234809302639847378856314037601) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (192758660105697484555409015284289942920547622963910708994374745567036162234809302639847378856314037601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (192758660105697484555409015284289942920547622963910708994374745567036162234809302639847378856314037601 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P01AtanP4 * (q11EdgeS001G016082P01AtanDown ^ 2)) = q11EdgeS001G016082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P01AtanDown ^ 2) 4 q11EdgeS001G016082P01AtanP4 q11EdgeS001G016082P01AtanP5 q11EdgeS001G016082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c6f992eb1f115c87 : q11EdgeS001G016082P01AtanP6 = N3.frac (34835069276467222692129034546429135698661306100698070188890408118930500434844619868536207231962160734858283750606966464321) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P01AtanP6_exact : (q11EdgeS001G016082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P01AtanP6 := by
  have hBridge1 : q11EdgeS001G016082P01AtanP6 = N3.frac (34835069276467222692129034546429135698661306100698070188890408118930500434844619868536207231962160734858283750606966464321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c6f992eb1f115c87
  have hBridge2 : q11EdgeS001G016082P01AtanP5 = N3.frac (192758660105697484555409015284289942920547622963910708994374745567036162234809302639847378856314037601) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ecb962d8bdc36e31
  have hBridge3 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13443160689 : Int) * (13443160689 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (180718569310274954721 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P01AtanDown ^ 2) = (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanDown) := pow_two q11EdgeS001G016082P01AtanDown
  have hBridge10 : (q11EdgeS001G016082P01AtanDown ^ 2) = N3.frac (180718569310274954721) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (192758660105697484555409015284289942920547622963910708994374745567036162234809302639847378856314037601 : Int) * (180718569310274954721 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (34835069276467222692129034546429135698661306100698070188890408118930500434844619868536207231962160734858283750606966464321 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P01AtanP5 * (q11EdgeS001G016082P01AtanDown ^ 2)) = N3.frac (34835069276467222692129034546429135698661306100698070188890408118930500434844619868536207231962160734858283750606966464321) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34835069276467222692129034546429135698661306100698070188890408118930500434844619868536207231962160734858283750606966464321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (34835069276467222692129034546429135698661306100698070188890408118930500434844619868536207231962160734858283750606966464321 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P01AtanP5 * (q11EdgeS001G016082P01AtanDown ^ 2)) = q11EdgeS001G016082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P01AtanDown ^ 2) 5 q11EdgeS001G016082P01AtanP5 q11EdgeS001G016082P01AtanP6 q11EdgeS001G016082P01AtanP5_exact hBridge19
def q11EdgeS001G016082P01AtanSeries : QI := ⟨((1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057 : Rat) / (715 * 2 ^ 494)), ((1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS001G016082P01AtanShifted : QI := ⟨((1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057 : Rat) / (715 * 2 ^ 494)), ((1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS001G016082P01AtanPositive : QI := ⟨((1061569588067863480093095654529655007587490989905614847107167990995934027979938206752130287094065398264182361356319145393951705387107568687217496943422512485086204501 : Rat) / (13637542724609375 * 2 ^ 494)), ((1061569588068497867905116800414341060011375947562893920028774576966663604130823341782530324503333106672134026849319412106429171634891270204498239823996125020135419307 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS001G016082P01AtanValue : QI := ⟨((836689496483 : Rat) / 549755813888), ((209172374121 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_37d8691749a1b07c : q11EdgeS001G016082P01AtanSeries.lo = N3.frac (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3af50845acf49080 : q11EdgeS001G016082P01AtanSeries.hi = N3.frac (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P01AtanSeries_exact : atser q11EdgeS001G016082P01AtanRatio = q11EdgeS001G016082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082P01AtanRatio q11EdgeS001G016082P01AtanDown q11EdgeS001G016082P01AtanUp q11EdgeS001G016082P01AtanH0 q11EdgeS001G016082P01AtanP6 q11EdgeS001G016082P01AtanSeries
    q11EdgeS001G016082P01AtanDown_exact q11EdgeS001G016082P01AtanUp_exact q11EdgeS001G016082P01AtanH0_exact q11EdgeS001G016082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P01AtanDown = N3.frac (13443160689) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G016082P01AtanUp = N3.frac (53772642757) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G016082P01AtanH0 = N3.frac (135336566135479153840781858405773236411699642577307749478776313932641543149051626880376984003889829756186899539821851) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_f5a5fede9efff136
  have hBridge7 : q11EdgeS001G016082P01AtanP6 = N3.frac (34835069276467222692129034546429135698661306100698070188890408118930500434844619868536207231962160734858283750606966464321) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_c6f992eb1f115c87
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (13443160689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13443160689 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G016082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (13443160689 : Int) * (135336566135479153840781858405773236411699642577307749478776313932641543149051626880376984003889829756186899539821851 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (1819351205656722009091382043944854982378064054770614181248145983283609786789628098109779576861473582465274182430525297426415339 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanH0) = N3.frac (1819351205656722009091382043944854982378064054770614181248145983283609786789628098109779576861473582465274182430525297426415339) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13443160689 : Int) * (34835069276467222692129034546429135698661306100698070188890408118930500434844619868536207231962160734858283750606966464321 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (468293433895995840891837786930079102348490220098300172621454338953572940168800599639854289033871223526346232102167051462701388277169 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanP6) = N3.frac (468293433895995840891837786930079102348490220098300172621454338953572940168800599639854289033871223526346232102167051462701388277169) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (468293433895995840891837786930079102348490220098300172621454338953572940168800599639854289033871223526346232102167051462701388277169 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (468293433895995840891837786930079102348490220098300172621454338953572940168800599639854289033871223526346232102167051462701388277169 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanP6) / (13 : Rat)) = N3.frac (468293433895995840891837786930079102348490220098300172621454338953572940168800599639854289033871223526346232102167051462701388277169) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((1819351205656722009091382043944854982378064054770614181248145983283609786789628098109779576861473582465274182430525297426415339 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (468293433895995840891837786930079102348490220098300172621454338953572940168800599639854289033871223526346232102167051462701388277169 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanH0) - ((q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanP6) / (13 : Rat))) = N3.frac (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((1819351205656722009091382043944854982378064054770614181248145983283609786789628098109779576861473582465274182430525297426415339 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (468293433895995840891837786930079102348490220098300172621454338953572940168800599639854289033871223526346232102167051462701388277169 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1787061776065650865161440340039142177497582652958184416115770088481455428701697520900234250398041650875908183624683598593553753624892665907117070096647 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanH0) + ((q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanP6) / (13 : Rat))) = N3.frac (1787061776065650865161440340039142177497582652958184416115770088481455428701697520900234250398041650875908183624683598593553753624892665907117070096647) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((53772642757 : Int) * 274877906944 - (13443160689 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G016082P01AtanUp - q11EdgeS001G016082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((1787061776065650865161440340039142177497582652958184416115770088481455428701697520900234250398041650875908183624683598593553753624892665907117070096647 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanH0) + ((q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P01AtanUp - q11EdgeS001G016082P01AtanDown)) = N3.frac (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G016082P01AtanSeries.lo = N3.frac (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_37d8691749a1b07c
  have hBridge52 : q11EdgeS001G016082P01AtanSeries.hi = N3.frac (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3af50845acf49080
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanH0) - ((q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanP6) / (13 : Rat))) = q11EdgeS001G016082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanH0) + ((q11EdgeS001G016082P01AtanDown * q11EdgeS001G016082P01AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P01AtanUp - q11EdgeS001G016082P01AtanDown)) = q11EdgeS001G016082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_607bf41cffe302b3 : q11EdgeS001G016082P01AtanShifted.lo = N3.frac (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7f3af332dc14a752 : q11EdgeS001G016082P01AtanShifted.hi = N3.frac (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P01AtanShifted_exact : atanS q11EdgeS001G016082P01AtanReduced = q11EdgeS001G016082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082P01AtanReduced q11EdgeS001G016082P01AtanRatio q11EdgeS001G016082P01AtanIndex q11EdgeS001G016082P01AtanSeries q11EdgeS001G016082P01AtanShifted
    q11EdgeS001G016082P01AtanIndex_exact q11EdgeS001G016082P01AtanRatio_exact q11EdgeS001G016082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P01AtanSeries.lo = N3.frac (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_37d8691749a1b07c
  have hBridge5 : q11EdgeS001G016082P01AtanSeries.hi = N3.frac (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3af50845acf49080
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G016082P01AtanSeries.lo) = N3.frac (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G016082P01AtanSeries.hi) = N3.frac (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G016082P01AtanShifted.lo = N3.frac (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_607bf41cffe302b3
  have hBridge17 : q11EdgeS001G016082P01AtanShifted.hi = N3.frac (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7f3af332dc14a752
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G016082P01AtanSeries.lo) = q11EdgeS001G016082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G016082P01AtanSeries.hi) = q11EdgeS001G016082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G016082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c75b851b78114f74 : q11EdgeS001G016082P01AtanPositive.lo = N3.frac (1061569588067863480093095654529655007587490989905614847107167990995934027979938206752130287094065398264182361356319145393951705387107568687217496943422512485086204501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a3e2a2b788bb45b : q11EdgeS001G016082P01AtanPositive.hi = N3.frac (1061569588068497867905116800414341060011375947562893920028774576966663604130823341782530324503333106672134026849319412106429171634891270204498239823996125020135419307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G016082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P01AtanPositive_exact : atanP q11EdgeS001G016082P01AtanMagnitude = q11EdgeS001G016082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082P01AtanMagnitude q11EdgeS001G016082P01AtanReduced q11EdgeS001G016082P01AtanShifted q11EdgeS001G016082P01AtanPositive
    q11EdgeS001G016082P01AtanReduced_exact q11EdgeS001G016082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P01AtanMagnitude = N3.frac (79312987543451221103) (3878875709375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3878875709375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3878875709374999999 rfl
  have hInt7 : (1 : Int) * 3878875709375000000 < (79312987543451221103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75434111834076221102 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082P01AtanShifted.lo = N3.frac (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_607bf41cffe302b3
  have hBridge24 : q11EdgeS001G016082P01AtanShifted.hi = N3.frac (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7f3af332dc14a752
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (1787061776098911005185207311350679234946537740450207044780821762919936420216203574724303339369448153356570004384744091582256493927131209277642476755207 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1061569588067863480093095654529655007587490989905614847107167990995934027979938206752130287094065398264182361356319145393951705387107568687217496943422512485086204501 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P01AtanShifted.hi) = N3.frac (1061569588067863480093095654529655007587490989905614847107167990995934027979938206752130287094065398264182361356319145393951705387107568687217496943422512485086204501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (1787061776065650813649162611479599679395426090649483157781845877668436440341720236007210831829975690491936389898849010695468222386517005009964359608057 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1061569588068497867905116800414341060011375947562893920028774576966663604130823341782530324503333106672134026849319412106429171634891270204498239823996125020135419307 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P01AtanShifted.lo) = N3.frac (1061569588068497867905116800414341060011375947562893920028774576966663604130823341782530324503333106672134026849319412106429171634891270204498239823996125020135419307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082P01AtanPositive.lo = N3.frac (1061569588067863480093095654529655007587490989905614847107167990995934027979938206752130287094065398264182361356319145393951705387107568687217496943422512485086204501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c75b851b78114f74
  have hBridge46 : q11EdgeS001G016082P01AtanPositive.hi = N3.frac (1061569588068497867905116800414341060011375947562893920028774576966663604130823341782530324503333106672134026849319412106429171634891270204498239823996125020135419307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a3e2a2b788bb45b
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1061569588067863480093095654529655007587490989905614847107167990995934027979938206752130287094065398264182361356319145393951705387107568687217496943422512485086204501 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1061569588067863480093095654529655007587490989905614847107167990995934027979938206752130287094065398264182361356319145393951705387107568687217496943422512485086204501 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P01AtanShifted.hi) = q11EdgeS001G016082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1061569588068497867905116800414341060011375947562893920028774576966663604130823341782530324503333106672134026849319412106429171634891270204498239823996125020135419307 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1061569588068497867905116800414341060011375947562893920028774576966663604130823341782530324503333106672134026849319412106429171634891270204498239823996125020135419307 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P01AtanShifted.lo) = q11EdgeS001G016082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082P01AtanValue_exact : atanI q11EdgeS001G016082P01AtanArgument = q11EdgeS001G016082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082P01AtanArgument q11EdgeS001G016082P01AtanMagnitude q11EdgeS001G016082P01AtanPositive q11EdgeS001G016082P01AtanValue
    q11EdgeS001G016082P01AtanMagnitude_exact q11EdgeS001G016082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P01AtanArgument = N3.frac (79312987543451221103) (3878875709375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3878875709375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3878875709374999999 rfl
  have hInt7 : (0 : Int) * 3878875709375000000 ≤ (79312987543451221103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79312987543451221103 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P01AtanPositive.lo = N3.frac (1061569588067863480093095654529655007587490989905614847107167990995934027979938206752130287094065398264182361356319145393951705387107568687217496943422512485086204501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c75b851b78114f74
  have hBridge10 : q11EdgeS001G016082P01AtanPositive.hi = N3.frac (1061569588068497867905116800414341060011375947562893920028774576966663604130823341782530324503333106672134026849319412106429171634891270204498239823996125020135419307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1a3e2a2b788bb45b
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1673378992966 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1061569588067863480093095654529655007587490989905614847107167990995934027979938206752130287094065398264182361356319145393951705387107568687217496943422512485086204501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 274204007138852878282091773344847181752068856503527109826590794019164783322197000889878495135399231383981855255748736850379859707819984071692859800815634576127819776 rfl
  have hInt13 : (1061569588067863480093095654529655007587490989905614847107167990995934027979938206752130287094065398264182361356319145393951705387107568687217496943422512485086204501 : Int) * 1099511627776 < ((1673378992966 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 423311684572376635917233857687063414688633540998177381693502089147129214570344379855752399767849755922041974666690555452821797358020992176431351399184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS001G016082P01AtanPositive.lo) = N3.frac (1673378992966) 1099511627776 := root129_rdn_cert (1673378992966 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1673378992968 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1061569588068497867905116800414341060011375947562893920028774576966663604130823341782530324503333106672134026849319412106429171634891270204498239823996125020135419307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 274205091264248576286691233622356720827115462137684000065459274819134185906359996459479580012407432216930812371556528367934810269849605621584535605495658191867871231 rfl
  have hInt17 : (1061569588068497867905116800414341060011375947562893920028774576966663604130823341782530324503333106672134026849319412106429171634891270204498239823996125020135419307 : Int) * 1099511627776 ≤ (1673378992968 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 423310600446980937912634397409553875613586935364020491454633608347159811986181384286151314890841555089093017550882763935266846795991370626539675594504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS001G016082P01AtanPositive.hi) = N3.frac (1673378992968) 1099511627776 := root129_rup_cert (1673378992968 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082P01AtanValue.lo = N3.frac (836689496483) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G016082P01AtanValue.hi = N3.frac (209172374121) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1673378992966 : Int) * 549755813888 = (836689496483 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082P01AtanPositive.lo) = q11EdgeS001G016082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1673378992968 : Int) * 137438953472 = (209172374121 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082P01AtanPositive.hi) = q11EdgeS001G016082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082P01 : EV := ⟨⟨((-242896951749 : Rat) / 549755813888), ((-485793903495 : Rat) / 1099511627776)⟩, ⟨((777964868207 : Rat) / 1099511627776), ((48622804263 : Rat) / 68719476736)⟩, ⟨((836689496483 : Rat) / 549755813888), ((209172374121 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G016082P01AtU_exact : edge q11EdgeS001G016082P01U q11EdgeS001G016082Y = q11EdgeS001G016082P01 := by
  refine q11Edge082_exact q11EdgeS001G016082P01U q11EdgeS001G016082Y q11EdgeS001G016082P01LogArgument q11EdgeS001G016082P01AtanArgument q11EdgeS001G016082P01LogValue q11EdgeS001G016082P01AtanValue q11EdgeS001G016082P01
    q11EdgeS001G016082P01LogArgument_exact q11EdgeS001G016082P01AtanArgument_exact q11EdgeS001G016082P01LogValue_exact q11EdgeS001G016082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P01U = N3.frac (79312987543451221103) (39135948127472922500) := rfl
  have hBridge5 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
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
  have hInt17 : 0 < (39135948127472922500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39135948127472922499 rfl
  have hInt18 : (0 : Int) * 39135948127472922500 ≤ (79312987543451221103 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79312987543451221103 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082P01LogValue.lo = N3.frac (777964868207) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G016082P01LogValue.hi = N3.frac (48622804263) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (777964868207 : Int) * (1099511627776 : Int) = (777964868207 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P01LogValue.lo) = N3.frac (777964868207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (48622804263 : Int) * (68719476736 : Int) = (48622804263 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P01LogValue.hi) = N3.frac (48622804263) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082P01AtanValue.lo = N3.frac (836689496483) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G016082P01AtanValue.hi = N3.frac (209172374121) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((777964868207 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-321546759569 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P01LogValue.lo) - (1 : Rat)) = N3.frac (-321546759569) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43030430030194852163338895360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79312987543451221103 : Int) * (-321546759569 : Int) * (43030430030194852163338895360000 : Int) = (-25502834136333201732485799984607 : Int) * 39135948127472922500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P01LogValue.lo) - (1 : Rat))) = N3.frac (-25502834136333201732485799984607) (43030430030194852163338895360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (537880375377435652041736192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (836689496483 : Int) * (537880375377435652041736192 : Int) = (81135364104927704815703125 : Int) * 15654379250989169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082P01AtanValue.lo) = N3.frac (81135364104927704815703125) (537880375377435652041736192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43030430030194852163338895360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (537880375377435652041736192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43030430030194852163338895360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-25502834136333201732485799984607 : Int) * 537880375377435652041736192 + (81135364104927704815703125 : Int) * 43030430030194852163338895360000) * (43030430030194852163338895360000 : Int) = (-19012005007938985347229549984607 : Int) * 43030430030194852163338895360000 * 537880375377435652041736192 := rfl
  have hBridge57 : ((q11EdgeS001G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P01AtanValue.lo)) = N3.frac (-19012005007938985347229549984607) (43030430030194852163338895360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((48622804263 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-20096672473 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P01LogValue.hi) - (1 : Rat)) = N3.frac (-20096672473) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39135948127472922500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2689401876887178260208680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (79312987543451221103 : Int) * (-20096672473 : Int) * (2689401876887178260208680960000 : Int) = (-1593927133515868046558896797719 : Int) * 39135948127472922500 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS001G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P01LogValue.hi) - (1 : Rat))) = N3.frac (-1593927133515868046558896797719) (2689401876887178260208680960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (134470093844358913010434048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (209172374121 : Int) * (134470093844358913010434048 : Int) = (20283841026256169177109375 : Int) * 15654379250989169 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082P01AtanValue.hi) = N3.frac (20283841026256169177109375) (134470093844358913010434048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2689401876887178260208680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (134470093844358913010434048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2689401876887178260208680960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1593927133515868046558896797719 : Int) * 134470093844358913010434048 + (20283841026256169177109375 : Int) * 2689401876887178260208680960000) * (2689401876887178260208680960000 : Int) = (-1188250312990744663016709297719 : Int) * 2689401876887178260208680960000 * 134470093844358913010434048 := rfl
  have hBridge77 : ((q11EdgeS001G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P01AtanValue.hi)) = N3.frac (-1188250312990744663016709297719) (2689401876887178260208680960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43030430030194852163338895360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-485793903498 : Int) * 43030430030194852163338895360000 ≤ (-19012005007938985347229549984607 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1461655951256790482561655635968 rfl
  have hInt80 : (-19012005007938985347229549984607 : Int) * 1099511627776 < ((-485793903498 : Int)+1) * 43030430030194852163338895360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41568774078938061680777239724031 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P01AtanValue.lo))) = N3.frac (-485793903498) 1099511627776 := root129_rdn_cert (-485793903498 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2689401876887178260208680960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-485793903495 : Int)-1) * 2689401876887178260208680960000 < (-1188250312990744663016709297719 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 696005363678508481681142317055 rfl
  have hInt84 : (-1188250312990744663016709297719 : Int) * 1099511627776 ≤ (-485793903495 : Int) * 2689401876887178260208680960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1993396513208669778527538642944 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P01AtanValue.hi))) = N3.frac (-485793903495) 1099511627776 := root129_rup_cert (-485793903495 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082P01.g.lo = N3.frac (-242896951749) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-485793903498 : Int) * 549755813888 = (-242896951749 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P01AtanValue.lo))) = q11EdgeS001G016082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082P01.g.hi = N3.frac (-485793903495) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-485793903495 : Int) * 1099511627776 = (-485793903495 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P01AtanValue.hi))) = q11EdgeS001G016082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082P01.l.lo = N3.frac (777964868207) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (777964868207 : Int) * 1099511627776 = (777964868207 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P01LogValue.lo) = q11EdgeS001G016082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082P01.l.hi = N3.frac (48622804263) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (48622804263 : Int) * 68719476736 = (48622804263 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P01LogValue.hi) = q11EdgeS001G016082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082P01.a.lo = N3.frac (836689496483) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (836689496483 : Int) * 549755813888 = (836689496483 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G016082P01AtanValue.lo = q11EdgeS001G016082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082P01.a.hi = N3.frac (209172374121) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (209172374121 : Int) * 137438953472 = (209172374121 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G016082P01AtanValue.hi = q11EdgeS001G016082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082P01_exact : edge (q11EdgeS001G016082X - pinnedEdge 1) q11EdgeS001G016082Y = q11EdgeS001G016082P01 := by
  rw [q11EdgeS001G016082P01U_exact]
  exact q11EdgeS001G016082P01AtU_exact

end Li2Lean.P0.Q11Data
end
