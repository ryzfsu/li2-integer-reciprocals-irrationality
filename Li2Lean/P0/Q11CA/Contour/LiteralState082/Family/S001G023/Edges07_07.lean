/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G023.Coordinates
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
def q11EdgeS001G023082P07U : Rat := ((49936341713839397843 : Rat) / 39155305666688050625)
def q11EdgeS001G023082P07LogArgument : Rat := ((2512649247069102559824708495106833052649 : Rat) / 1533137961851773368627588096162562890625)
def q11EdgeS001G023082P07AtanArgument : Rat := ((49936341713839397843 : Rat) / 4360163220312500000)
theorem q11EdgeS001G023082P07U_exact : q11EdgeS001G023082X - pinnedEdge 7 = q11EdgeS001G023082P07U := by
  have hBridge1 : q11EdgeS001G023082X = N3.frac (751888484710907638369) (313242445333504405000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313242445333504405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39155305666688050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751888484710907638369 : Int) * 32 - (36 : Int) * 313242445333504405000) * (39155305666688050625 : Int) = (49936341713839397843 : Int) * 313242445333504405000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G023082X - pinnedEdge 7) = N3.frac (49936341713839397843) (39155305666688050625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G023082P07U = N3.frac (49936341713839397843) (39155305666688050625) := rfl
  have hInt9 : (39155305666688050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39155305666688050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (49936341713839397843 : Int) * 39155305666688050625 = (49936341713839397843 : Int) * 39155305666688050625 := rfl
  have hBridge12 : (q11EdgeS001G023082X - pinnedEdge 7) = q11EdgeS001G023082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G023082P07LogArgument_exact : q11EdgeS001G023082P07U ^ 2 + q11EdgeS001G023082Y ^ 2 = q11EdgeS001G023082P07LogArgument := by
  have hBridge1 : q11EdgeS001G023082P07U = N3.frac (49936341713839397843) (39155305666688050625) := rfl
  have hInt2 : (39155305666688050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39155305666688050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1533137961851773368627588096162562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (49936341713839397843 : Int) * (49936341713839397843 : Int) * (1533137961851773368627588096162562890625 : Int) = (2493638223761336689412110838856833052649 : Int) * 39155305666688050625 * 39155305666688050625 := rfl
  have hBridge6 : (q11EdgeS001G023082P07U * q11EdgeS001G023082P07U) = N3.frac (2493638223761336689412110838856833052649) (1533137961851773368627588096162562890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07U ^ 2) = (q11EdgeS001G023082P07U * q11EdgeS001G023082P07U) := pow_two q11EdgeS001G023082P07U
  have hBridge8 : (q11EdgeS001G023082P07U ^ 2) = N3.frac (2493638223761336689412110838856833052649) (1533137961851773368627588096162562890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt10 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6976261152500000 : Int) * (6976261152500000 : Int) * (3924833182340539823686625526176161 : Int) = (48668219667880628256250000000000 : Int) * 62648489066700881 * 62648489066700881 := rfl
  have hBridge14 : (q11EdgeS001G023082Y * q11EdgeS001G023082Y) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G023082Y ^ 2) = (q11EdgeS001G023082Y * q11EdgeS001G023082Y) := pow_two q11EdgeS001G023082Y
  have hBridge16 : (q11EdgeS001G023082Y ^ 2) = N3.frac (48668219667880628256250000000000) (3924833182340539823686625526176161) := hBridge15.trans hBridge14
  have hInt17 : (1533137961851773368627588096162562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924833182340539823686625526176161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1533137961851773368627588096162562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((2493638223761336689412110838856833052649 : Int) * 3924833182340539823686625526176161 + (48668219667880628256250000000000 : Int) * 1533137961851773368627588096162562890625) * (1533137961851773368627588096162562890625 : Int) = (2512649247069102559824708495106833052649 : Int) * 1533137961851773368627588096162562890625 * 3924833182340539823686625526176161 := rfl
  have hBridge21 : ((q11EdgeS001G023082P07U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = N3.frac (2512649247069102559824708495106833052649) (1533137961851773368627588096162562890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G023082P07LogArgument = N3.frac (2512649247069102559824708495106833052649) (1533137961851773368627588096162562890625) := rfl
  have hInt23 : (1533137961851773368627588096162562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1533137961851773368627588096162562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2512649247069102559824708495106833052649 : Int) * 1533137961851773368627588096162562890625 = (2512649247069102559824708495106833052649 : Int) * 1533137961851773368627588096162562890625 := rfl
  have hBridge26 : ((q11EdgeS001G023082P07U ^ 2) + (q11EdgeS001G023082Y ^ 2)) = q11EdgeS001G023082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G023082P07AtanArgument_exact : q11EdgeS001G023082P07U / q11EdgeS001G023082Y = q11EdgeS001G023082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G023082P07U = N3.frac (49936341713839397843) (39155305666688050625) := rfl
  have hBridge2 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
  have hInt3 : (39155305666688050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4360163220312500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6976261152500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (49936341713839397843 : Int) * 62648489066700881 * (4360163220312500000 : Int) = (49936341713839397843 : Int) * 39155305666688050625 * (6976261152500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G023082P07U / q11EdgeS001G023082Y) = N3.frac (49936341713839397843) (4360163220312500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G023082P07AtanArgument = N3.frac (49936341713839397843) (4360163220312500000) := rfl
  have hInt10 : (4360163220312500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4360163220312500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49936341713839397843 : Int) * 4360163220312500000 = (49936341713839397843 : Int) * 4360163220312500000 := rfl
  have hBridge13 : (q11EdgeS001G023082P07U / q11EdgeS001G023082Y) = q11EdgeS001G023082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G023082P07LogK : Int := 1
def q11EdgeS001G023082P07LogDown : Rat := ((225247754313 : Rat) / 274877906944)
def q11EdgeS001G023082P07LogUp : Rat := ((900991017253 : Rat) / 1099511627776)
def q11EdgeS001G023082P07LogY : Rat := ((-49630152631 : Rat) / 500125661257)
theorem q11EdgeS001G023082P07LogK_exact : logRed q11EdgeS001G023082P07LogArgument = q11EdgeS001G023082P07LogK := by
  have hBridge1 : q11EdgeS001G023082P07LogArgument = N3.frac (2512649247069102559824708495106833052649) (1533137961851773368627588096162562890625) := rfl
  have hInt2 : (1533137961851773368627588096162562890625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-183296973251039713470083165694342043901 : Int) * 2512649247069102559824708495106833052649 + (300404147108189773500382238182432989254 : Int) * 1533137961851773368627588096162562890625 = 1 := rfl
  have hBridge4 : q11EdgeS001G023082P07LogArgument.num = (2512649247069102559824708495106833052649 : Int) ∧ q11EdgeS001G023082P07LogArgument.den = (1533137961851773368627588096162562890625 : Nat) := N3.canonical hInt2 (-183296973251039713470083165694342043901) (300404147108189773500382238182432989254) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 130 ≤ 2512649247069102559824708495106833052649 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2512649247069102559824708495106833052649 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2512649247069102559824708495106833052649 = 130 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1533137961851773368627588096162562890625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1533137961851773368627588096162562890625 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1533137961851773368627588096162562890625 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1533137961851773368627588096162562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1533137961851773368627588096162562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2512649247069102559824708495106833052649 : Int) * 1 * (1533137961851773368627588096162562890625 : Int) = (2512649247069102559824708495106833052649 : Int) * 1533137961851773368627588096162562890625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G023082P07LogArgument / pow2z (0 : Int)) = N3.frac (2512649247069102559824708495106833052649) (1533137961851773368627588096162562890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1533137961851773368627588096162562890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1533137961851773368627588096162562890624 rfl
  have hInt41 : (4 : Int) * 1533137961851773368627588096162562890625 < (2512649247069102559824708495106833052649 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1405395893800214204963773100670247595446 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G023082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (130 : Int) - 130 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G023082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G023082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2512649247069102559824708495106833052649 : Int) - (Nat.log2 1533137961851773368627588096162562890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G023082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G023082P07LogDown_exact : rdn (q11EdgeS001G023082P07LogArgument / pow2z q11EdgeS001G023082P07LogK) = q11EdgeS001G023082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G023082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P07LogArgument = N3.frac (2512649247069102559824708495106833052649) (1533137961851773368627588096162562890625) := rfl
  have hInt10 : (1533137961851773368627588096162562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3066275923703546737255176192325125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2512649247069102559824708495106833052649 : Int) * 1 * (3066275923703546737255176192325125781250 : Int) = (2512649247069102559824708495106833052649 : Int) * 1533137961851773368627588096162562890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P07LogArgument / pow2z q11EdgeS001G023082P07LogK) = N3.frac (2512649247069102559824708495106833052649) (3066275923703546737255176192325125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3066275923703546737255176192325125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900991017252 : Int) * 3066275923703546737255176192325125781250 ≤ (2512649247069102559824708495106833052649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2115238628486894854102267971092370653624 rfl
  have hInt18 : (2512649247069102559824708495106833052649 : Int) * 1099511627776 < ((900991017252 : Int)+1) * 3066275923703546737255176192325125781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951037295216651883152908221232755127625 rfl
  have hBridge19 : (rdn (q11EdgeS001G023082P07LogArgument / pow2z q11EdgeS001G023082P07LogK)) = N3.frac (900991017252) 1099511627776 := root129_rdn_cert (900991017252 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P07LogDown = N3.frac (225247754313) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900991017252 : Int) * 274877906944 = (225247754313 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G023082P07LogArgument / pow2z q11EdgeS001G023082P07LogK)) = q11EdgeS001G023082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P07LogUp_exact : rup (q11EdgeS001G023082P07LogArgument / pow2z q11EdgeS001G023082P07LogK) = q11EdgeS001G023082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G023082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G023082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G023082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P07LogArgument = N3.frac (2512649247069102559824708495106833052649) (1533137961851773368627588096162562890625) := rfl
  have hInt10 : (1533137961851773368627588096162562890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3066275923703546737255176192325125781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2512649247069102559824708495106833052649 : Int) * 1 * (3066275923703546737255176192325125781250 : Int) = (2512649247069102559824708495106833052649 : Int) * 1533137961851773368627588096162562890625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P07LogArgument / pow2z q11EdgeS001G023082P07LogK) = N3.frac (2512649247069102559824708495106833052649) (3066275923703546737255176192325125781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3066275923703546737255176192325125781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900991017253 : Int)-1) * 3066275923703546737255176192325125781250 < (2512649247069102559824708495106833052649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2115238628486894854102267971092370653623 rfl
  have hInt18 : (2512649247069102559824708495106833052649 : Int) * 1099511627776 ≤ (900991017253 : Int) * 3066275923703546737255176192325125781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951037295216651883152908221232755127626 rfl
  have hBridge19 : (rup (q11EdgeS001G023082P07LogArgument / pow2z q11EdgeS001G023082P07LogK)) = N3.frac (900991017253) 1099511627776 := root129_rup_cert (900991017253 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G023082P07LogUp = N3.frac (900991017253) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900991017253 : Int) * 1099511627776 = (900991017253 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G023082P07LogArgument / pow2z q11EdgeS001G023082P07LogK)) = q11EdgeS001G023082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G023082P07LogY_exact : logCoordinate q11EdgeS001G023082P07LogDown = q11EdgeS001G023082P07LogY := by
  have hBridge1 : q11EdgeS001G023082P07LogDown = N3.frac (225247754313) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((225247754313 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-49630152631 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G023082P07LogDown - (1 : Rat)) = N3.frac (-49630152631) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((225247754313 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (500125661257 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G023082P07LogDown + (1 : Rat)) = N3.frac (500125661257) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-49630152631 : Int) * 274877906944 * (500125661257 : Int) = (-49630152631 : Int) * 274877906944 * (500125661257 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G023082P07LogDown - (1 : Rat)) / (q11EdgeS001G023082P07LogDown + (1 : Rat))) = N3.frac (-49630152631) (500125661257) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G023082P07LogDown = ((q11EdgeS001G023082P07LogDown - (1 : Rat)) / (q11EdgeS001G023082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G023082P07LogDown = N3.frac (-49630152631) (500125661257) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hInt23 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-49630152631 : Int) * 500125661257 = (-49630152631 : Int) * 500125661257 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G023082P07LogDown = q11EdgeS001G023082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G023082P07LogH0 : Rat := ((3403504584195456487291874649487640829035647272848721450352651212914154989263056235107803736889550582769417924990233888812 : Rat) / 3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785)
def q11EdgeS001G023082P07LogH1 : Rat := ((4547698808383923184738774788189635935540213138928774192775628778700075502593866996956883310591907 : Rat) / 13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465)
def q11EdgeS001G023082P07LogH2 : Rat := ((10921332735504148409601512282639511355364581622390489302656627662061281632 : Rat) / 54222316860368663454763470287617211875999297453181012400780901194741553785)
def q11EdgeS001G023082P07LogH3 : Rat := ((6241544319191504459978660499974403548693530756175 : Rat) / 43356058042787088253269870981686676907279031143893)
def q11EdgeS001G023082P07LogH4 : Rat := ((2773550815976853825019988 : Rat) / 24762442027727399571184851)
def q11EdgeS001G023082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P07LogP1 : Rat := ((2463152050176356222161 : Rat) / 250125677047751510820049)
def q11EdgeS001G023082P07LogP2 : Rat := ((6067118022287986880323346677194899987509921 : Rat) / 62562854318596086945555369381943256720460362401)
def q11EdgeS001G023082P07LogP3 : Rat := ((14944234195260574588457183194581063599898441240981525753067559281 : Rat) / 15648576294478690751735489260495587843001240246228286407151775236577649)
def q11EdgeS001G023082P07LogP4 : Rat := ((36809921096371693267501604068364361842970039078075549091328294924896401361802073426241 : Rat) / 3914110740489877046595639664137048869791038828848595302834231966134051725818969102980254484801)
def q11EdgeS001G023082P07LogP5 : Rat := ((90668432615357842456418381468195278908957756672815714406900870027155521510305927422567432344518592243126801 : Rat) / 979019599004906509301867283557597304900713077011280307789855876952024346240566948247243615659908781040374509516575249)
def q11EdgeS001G023082P07LogP6 : Rat := ((223330135682795473375407677895824969087490153675046718042327680473527016662942366512417513630246720970325136237315891442449236961 : Rat) / 244877940044120431935759178036362781037626683465263185413265854775307572053501094922546280895990906944792609061606116655872487322934006367201)
theorem q11EdgeS001G023082P07LogH6_exact : hsum (q11EdgeS001G023082P07LogY ^ 2) 6 0 = q11EdgeS001G023082P07LogH6 := by
  have hBridge1 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hInt2 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49630152631 : Int) * (-49630152631 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 500125661257 * 500125661257 := rfl
  have hBridge6 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07LogY ^ 2) = (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) := pow_two q11EdgeS001G023082P07LogY
  have hBridge8 : (q11EdgeS001G023082P07LogY ^ 2) = N3.frac (2463152050176356222161) (250125677047751510820049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G023082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G023082P07LogH5_exact : hsum (q11EdgeS001G023082P07LogY ^ 2) 5 1 = q11EdgeS001G023082P07LogH5 := by
  have hBridge1 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hInt2 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49630152631 : Int) * (-49630152631 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 500125661257 * 500125661257 := rfl
  have hBridge6 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07LogY ^ 2) = (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) := pow_two q11EdgeS001G023082P07LogY
  have hBridge8 : (q11EdgeS001G023082P07LogY ^ 2) = N3.frac (2463152050176356222161) (250125677047751510820049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2463152050176356222161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 250125677047751510820049 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH6)) = q11EdgeS001G023082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P07LogY ^ 2) 5 0 q11EdgeS001G023082P07LogH6 q11EdgeS001G023082P07LogH5 q11EdgeS001G023082P07LogH6_exact hBridge32
theorem q11EdgeS001G023082P07LogH4_exact : hsum (q11EdgeS001G023082P07LogY ^ 2) 4 2 = q11EdgeS001G023082P07LogH4 := by
  have hBridge1 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hInt2 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49630152631 : Int) * (-49630152631 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 500125661257 * 500125661257 := rfl
  have hBridge6 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07LogY ^ 2) = (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) := pow_two q11EdgeS001G023082P07LogY
  have hBridge8 : (q11EdgeS001G023082P07LogY ^ 2) = N3.frac (2463152050176356222161) (250125677047751510820049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P07LogH4 = N3.frac (2773550815976853825019988) (24762442027727399571184851) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2751382447525266619020539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2463152050176356222161 : Int) * (1 : Int) * (2751382447525266619020539 : Int) = (2463152050176356222161 : Int) * 250125677047751510820049 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH5) = N3.frac (2463152050176356222161) (2751382447525266619020539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2751382447525266619020539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24762442027727399571184851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2751382447525266619020539 + (2463152050176356222161 : Int) * 9) * (24762442027727399571184851 : Int) = (2773550815976853825019988 : Int) * 9 * 2751382447525266619020539 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH5)) = N3.frac (2773550815976853825019988) (24762442027727399571184851) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24762442027727399571184851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24762442027727399571184851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2773550815976853825019988 : Int) * 24762442027727399571184851 = (2773550815976853825019988 : Int) * 24762442027727399571184851 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH5)) = q11EdgeS001G023082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P07LogY ^ 2) 4 1 q11EdgeS001G023082P07LogH5 q11EdgeS001G023082P07LogH4 q11EdgeS001G023082P07LogH5_exact hBridge32
theorem q11EdgeS001G023082P07LogH3_exact : hsum (q11EdgeS001G023082P07LogY ^ 2) 3 3 = q11EdgeS001G023082P07LogH3 := by
  have hBridge1 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hInt2 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49630152631 : Int) * (-49630152631 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 500125661257 * 500125661257 := rfl
  have hBridge6 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07LogY ^ 2) = (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) := pow_two q11EdgeS001G023082P07LogY
  have hBridge8 : (q11EdgeS001G023082P07LogY ^ 2) = N3.frac (2463152050176356222161) (250125677047751510820049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P07LogH3 = N3.frac (6241544319191504459978660499974403548693530756175) (43356058042787088253269870981686676907279031143893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P07LogH4 = N3.frac (2773550815976853825019988) (24762442027727399571184851) := rfl
  have hInt19 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24762442027727399571184851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6193722577541012607609981568812382415325575877699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2463152050176356222161 : Int) * (2773550815976853825019988 : Int) * (6193722577541012607609981568812382415325575877699 : Int) = (6831677378641693195525561594574447623993554068 : Int) * 250125677047751510820049 * 24762442027727399571184851 := rfl
  have hBridge23 : ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH4) = N3.frac (6831677378641693195525561594574447623993554068) (6193722577541012607609981568812382415325575877699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6193722577541012607609981568812382415325575877699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (43356058042787088253269870981686676907279031143893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6193722577541012607609981568812382415325575877699 + (6831677378641693195525561594574447623993554068 : Int) * 7) * (43356058042787088253269870981686676907279031143893 : Int) = (6241544319191504459978660499974403548693530756175 : Int) * 7 * 6193722577541012607609981568812382415325575877699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH4)) = N3.frac (6241544319191504459978660499974403548693530756175) (43356058042787088253269870981686676907279031143893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (43356058042787088253269870981686676907279031143893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43356058042787088253269870981686676907279031143893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6241544319191504459978660499974403548693530756175 : Int) * 43356058042787088253269870981686676907279031143893 = (6241544319191504459978660499974403548693530756175 : Int) * 43356058042787088253269870981686676907279031143893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH4)) = q11EdgeS001G023082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P07LogY ^ 2) 3 2 q11EdgeS001G023082P07LogH4 q11EdgeS001G023082P07LogH3 q11EdgeS001G023082P07LogH4_exact hBridge32
theorem q11EdgeS001G023082P07LogH2_exact : hsum (q11EdgeS001G023082P07LogY ^ 2) 2 4 = q11EdgeS001G023082P07LogH2 := by
  have hBridge1 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hInt2 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49630152631 : Int) * (-49630152631 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 500125661257 * 500125661257 := rfl
  have hBridge6 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07LogY ^ 2) = (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) := pow_two q11EdgeS001G023082P07LogY
  have hBridge8 : (q11EdgeS001G023082P07LogY ^ 2) = N3.frac (2463152050176356222161) (250125677047751510820049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P07LogH2 = N3.frac (10921332735504148409601512282639511355364581622390489302656627662061281632) (54222316860368663454763470287617211875999297453181012400780901194741553785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P07LogH3 = N3.frac (6241544319191504459978660499974403548693530756175) (43356058042787088253269870981686676907279031143893) := rfl
  have hInt19 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43356058042787088253269870981686676907279031143893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10844463372073732690952694057523442375199859490636202480156180238948310757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2463152050176356222161 : Int) * (6241544319191504459978660499974403548693530756175 : Int) * (10844463372073732690952694057523442375199859490636202480156180238948310757 : Int) = (15373872686083143729763645023213796032944426350857364500089484622594175 : Int) * 250125677047751510820049 * 43356058042787088253269870981686676907279031143893 := rfl
  have hBridge23 : ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH3) = N3.frac (15373872686083143729763645023213796032944426350857364500089484622594175) (10844463372073732690952694057523442375199859490636202480156180238948310757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10844463372073732690952694057523442375199859490636202480156180238948310757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54222316860368663454763470287617211875999297453181012400780901194741553785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10844463372073732690952694057523442375199859490636202480156180238948310757 + (15373872686083143729763645023213796032944426350857364500089484622594175 : Int) * 5) * (54222316860368663454763470287617211875999297453181012400780901194741553785 : Int) = (10921332735504148409601512282639511355364581622390489302656627662061281632 : Int) * 5 * 10844463372073732690952694057523442375199859490636202480156180238948310757 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH3)) = N3.frac (10921332735504148409601512282639511355364581622390489302656627662061281632) (54222316860368663454763470287617211875999297453181012400780901194741553785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54222316860368663454763470287617211875999297453181012400780901194741553785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54222316860368663454763470287617211875999297453181012400780901194741553785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10921332735504148409601512282639511355364581622390489302656627662061281632 : Int) * 54222316860368663454763470287617211875999297453181012400780901194741553785 = (10921332735504148409601512282639511355364581622390489302656627662061281632 : Int) * 54222316860368663454763470287617211875999297453181012400780901194741553785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH3)) = q11EdgeS001G023082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P07LogY ^ 2) 2 3 q11EdgeS001G023082P07LogH3 q11EdgeS001G023082P07LogH2 q11EdgeS001G023082P07LogH3_exact hBridge32
theorem q11EdgeS001G023082P07LogH1_exact : hsum (q11EdgeS001G023082P07LogY ^ 2) 1 5 = q11EdgeS001G023082P07LogH1 := by
  have hBridge1 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hInt2 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49630152631 : Int) * (-49630152631 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 500125661257 * 500125661257 := rfl
  have hBridge6 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07LogY ^ 2) = (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) := pow_two q11EdgeS001G023082P07LogY
  have hBridge8 : (q11EdgeS001G023082P07LogY ^ 2) = N3.frac (2463152050176356222161) (250125677047751510820049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P07LogH1 = N3.frac (4547698808383923184738774788189635935540213138928774192775628778700075502593866996956883310591907) (13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P07LogH2 = N3.frac (10921332735504148409601512282639511355364581622390489302656627662061281632) (54222316860368663454763470287617211875999297453181012400780901194741553785) := rfl
  have hInt19 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54222316860368663454763470287617211875999297453181012400780901194741553785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2463152050176356222161 : Int) * (10921332735504148409601512282639511355364581622390489302656627662061281632 : Int) * (13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465 : Int) = (26900903118115195920810976111344490931563291608646618002090857815245759272957683014689380646752 : Int) * 250125677047751510820049 * 54222316860368663454763470287617211875999297453181012400780901194741553785 := rfl
  have hBridge23 : ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH2) = N3.frac (26900903118115195920810976111344490931563291608646618002090857815245759272957683014689380646752) (13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465 + (26900903118115195920810976111344490931563291608646618002090857815245759272957683014689380646752 : Int) * 3) * (13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465 : Int) = (4547698808383923184738774788189635935540213138928774192775628778700075502593866996956883310591907 : Int) * 3 * 13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH2)) = N3.frac (4547698808383923184738774788189635935540213138928774192775628778700075502593866996956883310591907) (13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4547698808383923184738774788189635935540213138928774192775628778700075502593866996956883310591907 : Int) * 13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465 = (4547698808383923184738774788189635935540213138928774192775628778700075502593866996956883310591907 : Int) * 13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH2)) = q11EdgeS001G023082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P07LogY ^ 2) 1 4 q11EdgeS001G023082P07LogH2 q11EdgeS001G023082P07LogH1 q11EdgeS001G023082P07LogH2_exact hBridge32
theorem q11EdgeS001G023082P07LogH0_exact : hsum (q11EdgeS001G023082P07LogY ^ 2) 0 6 = q11EdgeS001G023082P07LogH0 := by
  have hBridge1 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hInt2 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-49630152631 : Int) * (-49630152631 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 500125661257 * 500125661257 := rfl
  have hBridge6 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07LogY ^ 2) = (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) := pow_two q11EdgeS001G023082P07LogY
  have hBridge8 : (q11EdgeS001G023082P07LogY ^ 2) = N3.frac (2463152050176356222161) (250125677047751510820049) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G023082P07LogH0 = N3.frac (3403504584195456487291874649487640829035647272848721450352651212914154989263056235107803736889550582769417924990233888812) (3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G023082P07LogH1 = N3.frac (4547698808383923184738774788189635935540213138928774192775628778700075502593866996956883310591907) (13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465) := rfl
  have hInt19 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2463152050176356222161 : Int) * (4547698808383923184738774788189635935540213138928774192775628778700075502593866996956883310591907 : Int) * (3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785 : Int) = (11201673643455432560904511960566167554676461004635183860800599275390629539491759431104608627966656464520249515300651027 : Int) * 250125677047751510820049 * 13562393715797423966453891436234874333825949541960382724320613762654489229962727941826581789835465 := rfl
  have hBridge23 : ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH1) = N3.frac (11201673643455432560904511960566167554676461004635183860800599275390629539491759431104608627966656464520249515300651027) (3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785 + (11201673643455432560904511960566167554676461004635183860800599275390629539491759431104608627966656464520249515300651027 : Int) * 1) * (3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785 : Int) = (3403504584195456487291874649487640829035647272848721450352651212914154989263056235107803736889550582769417924990233888812 : Int) * 1 * 3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH1)) = N3.frac (3403504584195456487291874649487640829035647272848721450352651212914154989263056235107803736889550582769417924990233888812) (3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3403504584195456487291874649487640829035647272848721450352651212914154989263056235107803736889550582769417924990233888812 : Int) * 3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785 = (3403504584195456487291874649487640829035647272848721450352651212914154989263056235107803736889550582769417924990233888812 : Int) * 3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G023082P07LogY ^ 2) * q11EdgeS001G023082P07LogH1)) = q11EdgeS001G023082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G023082P07LogY ^ 2) 0 5 q11EdgeS001G023082P07LogH1 q11EdgeS001G023082P07LogH0 q11EdgeS001G023082P07LogH1_exact hBridge32
theorem q11EdgeS001G023082P07LogP0_exact : (q11EdgeS001G023082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P07LogP0 := by
  have hBridge1 : q11EdgeS001G023082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G023082P07LogP1_exact : (q11EdgeS001G023082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P07LogP1 := by
  have hBridge1 : q11EdgeS001G023082P07LogP1 = N3.frac (2463152050176356222161) (250125677047751510820049) := rfl
  have hBridge2 : q11EdgeS001G023082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hInt4 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49630152631 : Int) * (-49630152631 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 500125661257 * 500125661257 := rfl
  have hBridge8 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P07LogY ^ 2) = (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) := pow_two q11EdgeS001G023082P07LogY
  have hBridge10 : (q11EdgeS001G023082P07LogY ^ 2) = N3.frac (2463152050176356222161) (250125677047751510820049) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2463152050176356222161 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 1 * 250125677047751510820049 := rfl
  have hBridge15 : (q11EdgeS001G023082P07LogP0 * (q11EdgeS001G023082P07LogY ^ 2)) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2463152050176356222161 : Int) * 250125677047751510820049 = (2463152050176356222161 : Int) * 250125677047751510820049 := rfl
  have hBridge19 : (q11EdgeS001G023082P07LogP0 * (q11EdgeS001G023082P07LogY ^ 2)) = q11EdgeS001G023082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P07LogY ^ 2) 0 q11EdgeS001G023082P07LogP0 q11EdgeS001G023082P07LogP1 q11EdgeS001G023082P07LogP0_exact hBridge19
theorem q11EdgeS001G023082P07LogP2_exact : (q11EdgeS001G023082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P07LogP2 := by
  have hBridge1 : q11EdgeS001G023082P07LogP2 = N3.frac (6067118022287986880323346677194899987509921) (62562854318596086945555369381943256720460362401) := rfl
  have hBridge2 : q11EdgeS001G023082P07LogP1 = N3.frac (2463152050176356222161) (250125677047751510820049) := rfl
  have hBridge3 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hInt4 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49630152631 : Int) * (-49630152631 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 500125661257 * 500125661257 := rfl
  have hBridge8 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P07LogY ^ 2) = (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) := pow_two q11EdgeS001G023082P07LogY
  have hBridge10 : (q11EdgeS001G023082P07LogY ^ 2) = N3.frac (2463152050176356222161) (250125677047751510820049) := hBridge9.trans hBridge8
  have hInt11 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (62562854318596086945555369381943256720460362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2463152050176356222161 : Int) * (2463152050176356222161 : Int) * (62562854318596086945555369381943256720460362401 : Int) = (6067118022287986880323346677194899987509921 : Int) * 250125677047751510820049 * 250125677047751510820049 := rfl
  have hBridge15 : (q11EdgeS001G023082P07LogP1 * (q11EdgeS001G023082P07LogY ^ 2)) = N3.frac (6067118022287986880323346677194899987509921) (62562854318596086945555369381943256720460362401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62562854318596086945555369381943256720460362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (62562854318596086945555369381943256720460362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6067118022287986880323346677194899987509921 : Int) * 62562854318596086945555369381943256720460362401 = (6067118022287986880323346677194899987509921 : Int) * 62562854318596086945555369381943256720460362401 := rfl
  have hBridge19 : (q11EdgeS001G023082P07LogP1 * (q11EdgeS001G023082P07LogY ^ 2)) = q11EdgeS001G023082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P07LogY ^ 2) 1 q11EdgeS001G023082P07LogP1 q11EdgeS001G023082P07LogP2 q11EdgeS001G023082P07LogP1_exact hBridge19
theorem q11EdgeS001G023082P07LogP3_exact : (q11EdgeS001G023082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P07LogP3 := by
  have hBridge1 : q11EdgeS001G023082P07LogP3 = N3.frac (14944234195260574588457183194581063599898441240981525753067559281) (15648576294478690751735489260495587843001240246228286407151775236577649) := rfl
  have hBridge2 : q11EdgeS001G023082P07LogP2 = N3.frac (6067118022287986880323346677194899987509921) (62562854318596086945555369381943256720460362401) := rfl
  have hBridge3 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hInt4 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49630152631 : Int) * (-49630152631 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 500125661257 * 500125661257 := rfl
  have hBridge8 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P07LogY ^ 2) = (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) := pow_two q11EdgeS001G023082P07LogY
  have hBridge10 : (q11EdgeS001G023082P07LogY ^ 2) = N3.frac (2463152050176356222161) (250125677047751510820049) := hBridge9.trans hBridge8
  have hInt11 : (62562854318596086945555369381943256720460362401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15648576294478690751735489260495587843001240246228286407151775236577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6067118022287986880323346677194899987509921 : Int) * (2463152050176356222161 : Int) * (15648576294478690751735489260495587843001240246228286407151775236577649 : Int) = (14944234195260574588457183194581063599898441240981525753067559281 : Int) * 62562854318596086945555369381943256720460362401 * 250125677047751510820049 := rfl
  have hBridge15 : (q11EdgeS001G023082P07LogP2 * (q11EdgeS001G023082P07LogY ^ 2)) = N3.frac (14944234195260574588457183194581063599898441240981525753067559281) (15648576294478690751735489260495587843001240246228286407151775236577649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15648576294478690751735489260495587843001240246228286407151775236577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15648576294478690751735489260495587843001240246228286407151775236577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14944234195260574588457183194581063599898441240981525753067559281 : Int) * 15648576294478690751735489260495587843001240246228286407151775236577649 = (14944234195260574588457183194581063599898441240981525753067559281 : Int) * 15648576294478690751735489260495587843001240246228286407151775236577649 := rfl
  have hBridge19 : (q11EdgeS001G023082P07LogP2 * (q11EdgeS001G023082P07LogY ^ 2)) = q11EdgeS001G023082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P07LogY ^ 2) 2 q11EdgeS001G023082P07LogP2 q11EdgeS001G023082P07LogP3 q11EdgeS001G023082P07LogP2_exact hBridge19
theorem q11EdgeS001G023082P07LogP4_exact : (q11EdgeS001G023082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P07LogP4 := by
  have hBridge1 : q11EdgeS001G023082P07LogP4 = N3.frac (36809921096371693267501604068364361842970039078075549091328294924896401361802073426241) (3914110740489877046595639664137048869791038828848595302834231966134051725818969102980254484801) := rfl
  have hBridge2 : q11EdgeS001G023082P07LogP3 = N3.frac (14944234195260574588457183194581063599898441240981525753067559281) (15648576294478690751735489260495587843001240246228286407151775236577649) := rfl
  have hBridge3 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hInt4 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49630152631 : Int) * (-49630152631 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 500125661257 * 500125661257 := rfl
  have hBridge8 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P07LogY ^ 2) = (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) := pow_two q11EdgeS001G023082P07LogY
  have hBridge10 : (q11EdgeS001G023082P07LogY ^ 2) = N3.frac (2463152050176356222161) (250125677047751510820049) := hBridge9.trans hBridge8
  have hInt11 : (15648576294478690751735489260495587843001240246228286407151775236577649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3914110740489877046595639664137048869791038828848595302834231966134051725818969102980254484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14944234195260574588457183194581063599898441240981525753067559281 : Int) * (2463152050176356222161 : Int) * (3914110740489877046595639664137048869791038828848595302834231966134051725818969102980254484801 : Int) = (36809921096371693267501604068364361842970039078075549091328294924896401361802073426241 : Int) * 15648576294478690751735489260495587843001240246228286407151775236577649 * 250125677047751510820049 := rfl
  have hBridge15 : (q11EdgeS001G023082P07LogP3 * (q11EdgeS001G023082P07LogY ^ 2)) = N3.frac (36809921096371693267501604068364361842970039078075549091328294924896401361802073426241) (3914110740489877046595639664137048869791038828848595302834231966134051725818969102980254484801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3914110740489877046595639664137048869791038828848595302834231966134051725818969102980254484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3914110740489877046595639664137048869791038828848595302834231966134051725818969102980254484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36809921096371693267501604068364361842970039078075549091328294924896401361802073426241 : Int) * 3914110740489877046595639664137048869791038828848595302834231966134051725818969102980254484801 = (36809921096371693267501604068364361842970039078075549091328294924896401361802073426241 : Int) * 3914110740489877046595639664137048869791038828848595302834231966134051725818969102980254484801 := rfl
  have hBridge19 : (q11EdgeS001G023082P07LogP3 * (q11EdgeS001G023082P07LogY ^ 2)) = q11EdgeS001G023082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P07LogY ^ 2) 3 q11EdgeS001G023082P07LogP3 q11EdgeS001G023082P07LogP4 q11EdgeS001G023082P07LogP3_exact hBridge19
theorem q11EdgeS001G023082P07LogP5_exact : (q11EdgeS001G023082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P07LogP5 := by
  have hBridge1 : q11EdgeS001G023082P07LogP5 = N3.frac (90668432615357842456418381468195278908957756672815714406900870027155521510305927422567432344518592243126801) (979019599004906509301867283557597304900713077011280307789855876952024346240566948247243615659908781040374509516575249) := rfl
  have hBridge2 : q11EdgeS001G023082P07LogP4 = N3.frac (36809921096371693267501604068364361842970039078075549091328294924896401361802073426241) (3914110740489877046595639664137048869791038828848595302834231966134051725818969102980254484801) := rfl
  have hBridge3 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hInt4 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49630152631 : Int) * (-49630152631 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 500125661257 * 500125661257 := rfl
  have hBridge8 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P07LogY ^ 2) = (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) := pow_two q11EdgeS001G023082P07LogY
  have hBridge10 : (q11EdgeS001G023082P07LogY ^ 2) = N3.frac (2463152050176356222161) (250125677047751510820049) := hBridge9.trans hBridge8
  have hInt11 : (3914110740489877046595639664137048869791038828848595302834231966134051725818969102980254484801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (979019599004906509301867283557597304900713077011280307789855876952024346240566948247243615659908781040374509516575249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36809921096371693267501604068364361842970039078075549091328294924896401361802073426241 : Int) * (2463152050176356222161 : Int) * (979019599004906509301867283557597304900713077011280307789855876952024346240566948247243615659908781040374509516575249 : Int) = (90668432615357842456418381468195278908957756672815714406900870027155521510305927422567432344518592243126801 : Int) * 3914110740489877046595639664137048869791038828848595302834231966134051725818969102980254484801 * 250125677047751510820049 := rfl
  have hBridge15 : (q11EdgeS001G023082P07LogP4 * (q11EdgeS001G023082P07LogY ^ 2)) = N3.frac (90668432615357842456418381468195278908957756672815714406900870027155521510305927422567432344518592243126801) (979019599004906509301867283557597304900713077011280307789855876952024346240566948247243615659908781040374509516575249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (979019599004906509301867283557597304900713077011280307789855876952024346240566948247243615659908781040374509516575249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (979019599004906509301867283557597304900713077011280307789855876952024346240566948247243615659908781040374509516575249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90668432615357842456418381468195278908957756672815714406900870027155521510305927422567432344518592243126801 : Int) * 979019599004906509301867283557597304900713077011280307789855876952024346240566948247243615659908781040374509516575249 = (90668432615357842456418381468195278908957756672815714406900870027155521510305927422567432344518592243126801 : Int) * 979019599004906509301867283557597304900713077011280307789855876952024346240566948247243615659908781040374509516575249 := rfl
  have hBridge19 : (q11EdgeS001G023082P07LogP4 * (q11EdgeS001G023082P07LogY ^ 2)) = q11EdgeS001G023082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P07LogY ^ 2) 4 q11EdgeS001G023082P07LogP4 q11EdgeS001G023082P07LogP5 q11EdgeS001G023082P07LogP4_exact hBridge19
theorem q11EdgeS001G023082P07LogP6_exact : (q11EdgeS001G023082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P07LogP6 := by
  have hBridge1 : q11EdgeS001G023082P07LogP6 = N3.frac (223330135682795473375407677895824969087490153675046718042327680473527016662942366512417513630246720970325136237315891442449236961) (244877940044120431935759178036362781037626683465263185413265854775307572053501094922546280895990906944792609061606116655872487322934006367201) := rfl
  have hBridge2 : q11EdgeS001G023082P07LogP5 = N3.frac (90668432615357842456418381468195278908957756672815714406900870027155521510305927422567432344518592243126801) (979019599004906509301867283557597304900713077011280307789855876952024346240566948247243615659908781040374509516575249) := rfl
  have hBridge3 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hInt4 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-49630152631 : Int) * (-49630152631 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 500125661257 * 500125661257 := rfl
  have hBridge8 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P07LogY ^ 2) = (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) := pow_two q11EdgeS001G023082P07LogY
  have hBridge10 : (q11EdgeS001G023082P07LogY ^ 2) = N3.frac (2463152050176356222161) (250125677047751510820049) := hBridge9.trans hBridge8
  have hInt11 : (979019599004906509301867283557597304900713077011280307789855876952024346240566948247243615659908781040374509516575249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (244877940044120431935759178036362781037626683465263185413265854775307572053501094922546280895990906944792609061606116655872487322934006367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (90668432615357842456418381468195278908957756672815714406900870027155521510305927422567432344518592243126801 : Int) * (2463152050176356222161 : Int) * (244877940044120431935759178036362781037626683465263185413265854775307572053501094922546280895990906944792609061606116655872487322934006367201 : Int) = (223330135682795473375407677895824969087490153675046718042327680473527016662942366512417513630246720970325136237315891442449236961 : Int) * 979019599004906509301867283557597304900713077011280307789855876952024346240566948247243615659908781040374509516575249 * 250125677047751510820049 := rfl
  have hBridge15 : (q11EdgeS001G023082P07LogP5 * (q11EdgeS001G023082P07LogY ^ 2)) = N3.frac (223330135682795473375407677895824969087490153675046718042327680473527016662942366512417513630246720970325136237315891442449236961) (244877940044120431935759178036362781037626683465263185413265854775307572053501094922546280895990906944792609061606116655872487322934006367201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (244877940044120431935759178036362781037626683465263185413265854775307572053501094922546280895990906944792609061606116655872487322934006367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (244877940044120431935759178036362781037626683465263185413265854775307572053501094922546280895990906944792609061606116655872487322934006367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (223330135682795473375407677895824969087490153675046718042327680473527016662942366512417513630246720970325136237315891442449236961 : Int) * 244877940044120431935759178036362781037626683465263185413265854775307572053501094922546280895990906944792609061606116655872487322934006367201 = (223330135682795473375407677895824969087490153675046718042327680473527016662942366512417513630246720970325136237315891442449236961 : Int) * 244877940044120431935759178036362781037626683465263185413265854775307572053501094922546280895990906944792609061606116655872487322934006367201 := rfl
  have hBridge19 : (q11EdgeS001G023082P07LogP5 * (q11EdgeS001G023082P07LogY ^ 2)) = q11EdgeS001G023082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P07LogY ^ 2) 5 q11EdgeS001G023082P07LogP5 q11EdgeS001G023082P07LogP6 q11EdgeS001G023082P07LogP5_exact hBridge19
def q11EdgeS001G023082P07LogPositive : QI := ⟨((543181925029 : Rat) / 1099511627776), ((67897740629 : Rat) / 137438953472)⟩
theorem q11EdgeS001G023082P07LogPositive_exact : logPos q11EdgeS001G023082P07LogArgument q11EdgeS001G023082P07LogK = q11EdgeS001G023082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G023082P07LogArgument q11EdgeS001G023082P07LogK q11EdgeS001G023082P07LogDown q11EdgeS001G023082P07LogUp q11EdgeS001G023082P07LogY q11EdgeS001G023082P07LogH0 q11EdgeS001G023082P07LogP6 q11EdgeS001G023082P07LogPositive
    q11EdgeS001G023082P07LogDown_exact q11EdgeS001G023082P07LogUp_exact q11EdgeS001G023082P07LogY_exact q11EdgeS001G023082P07LogH0_exact q11EdgeS001G023082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P07LogDown = N3.frac (225247754313) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G023082P07LogUp = N3.frac (900991017253) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082P07LogY = N3.frac (-49630152631) (500125661257) := rfl
  have hBridge7 : q11EdgeS001G023082P07LogH0 = N3.frac (3403504584195456487291874649487640829035647272848721450352651212914154989263056235107803736889550582769417924990233888812) (3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785) := rfl
  have hBridge8 : q11EdgeS001G023082P07LogP6 = N3.frac (223330135682795473375407677895824969087490153675046718042327680473527016662942366512417513630246720970325136237315891442449236961) (244877940044120431935759178036362781037626683465263185413265854775307572053501094922546280895990906944792609061606116655872487322934006367201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (225247754313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 225247754312 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G023082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (500125661257 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 500125661256 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-49630152631 : Int) * 1 < (0 : Int) * 500125661257 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49630152630 rfl
  have hBridge16 : q11EdgeS001G023082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G023082P07LogY) = N3.frac (49630152631) (500125661257) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-49630152631) (500125661257))
  have hInt18 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1696577736323865250381887888267848445813979954195839771614189109747748248335151901122883644068860118013439306544623177075151142995745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-49630152631 : Int) * (3403504584195456487291874649487640829035647272848721450352651212914154989263056235107803736889550582769417924990233888812 : Int) * (1696577736323865250381887888267848445813979954195839771614189109747748248335151901122883644068860118013439306544623177075151142995745 : Int) = (-168916451993928695801014850700191240293146550691360947754205768472436790417515647157936520201020560611841210296292617086128243264372 : Int) * 500125661257 * 3392302910552001054730970137527074661480970811844086266491850613638764359723564475676699128261583926304897675474933237785 := rfl
  have hBridge22 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogH0) = N3.frac (-168916451993928695801014850700191240293146550691360947754205768472436790417515647157936520201020560611841210296292617086128243264372) (1696577736323865250381887888267848445813979954195839771614189109747748248335151901122883644068860118013439306544623177075151142995745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1696577736323865250381887888267848445813979954195839771614189109747748248335151901122883644068860118013439306544623177075151142995745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1696577736323865250381887888267848445813979954195839771614189109747748248335151901122883644068860118013439306544623177075151142995745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-168916451993928695801014850700191240293146550691360947754205768472436790417515647157936520201020560611841210296292617086128243264372 : Int) * (1696577736323865250381887888267848445813979954195839771614189109747748248335151901122883644068860118013439306544623177075151142995745 : Int) = (-337832903987857391602029701400382480586293101382721895508411536944873580835031294315873040402041121223682420592585234172256486528744 : Int) * 1 * 1696577736323865250381887888267848445813979954195839771614189109747748248335151901122883644068860118013439306544623177075151142995745 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogH0)) = N3.frac (-337832903987857391602029701400382480586293101382721895508411536944873580835031294315873040402041121223682420592585234172256486528744) (1696577736323865250381887888267848445813979954195839771614189109747748248335151901122883644068860118013439306544623177075151142995745) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (244877940044120431935759178036362781037626683465263185413265854775307572053501094922546280895990906944792609061606116655872487322934006367201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (122469741691817730776816019459742726657586545665972578794347782439440030628816408480111983931293518776023557199662049342994109234655719635768648481231657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49630152631 : Int) * (223330135682795473375407677895824969087490153675046718042327680473527016662942366512417513630246720970325136237315891442449236961 : Int) * (122469741691817730776816019459742726657586545665972578794347782439440030628816408480111983931293518776023557199662049342994109234655719635768648481231657 : Int) = (11083908721039078744377379815819078133472993119602214192496344300417344191883909931567624358266667659944504933153856730050582382843916594391 : Int) * 500125661257 * 244877940044120431935759178036362781037626683465263185413265854775307572053501094922546280895990906944792609061606116655872487322934006367201 := rfl
  have hBridge32 : ((-q11EdgeS001G023082P07LogY) * q11EdgeS001G023082P07LogP6) = N3.frac (11083908721039078744377379815819078133472993119602214192496344300417344191883909931567624358266667659944504933153856730050582382843916594391) (122469741691817730776816019459742726657586545665972578794347782439440030628816408480111983931293518776023557199662049342994109234655719635768648481231657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (500125661257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-49630152631 : Int) * (-49630152631 : Int) * (250125677047751510820049 : Int) = (2463152050176356222161 : Int) * 500125661257 * 500125661257 := rfl
  have hBridge37 : (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) = N3.frac (2463152050176356222161) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G023082P07LogY ^ 2) = (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogY) := pow_two q11EdgeS001G023082P07LogY
  have hBridge39 : (q11EdgeS001G023082P07LogY ^ 2) = N3.frac (2463152050176356222161) (250125677047751510820049) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 250125677047751510820049 - (2463152050176356222161 : Int) * 1) * (250125677047751510820049 : Int) = (247662524997575154597888 : Int) * 1 * 250125677047751510820049 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G023082P07LogY ^ 2)) = N3.frac (247662524997575154597888) (250125677047751510820049) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (122469741691817730776816019459742726657586545665972578794347782439440030628816408480111983931293518776023557199662049342994109234655719635768648481231657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (250125677047751510820049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (121263701596721139089779237787477301561220029513355021029786517262635530623913326461911371868707720243803526579050107705066592672402874777126783925878784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (247662524997575154597888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (11083908721039078744377379815819078133472993119602214192496344300417344191883909931567624358266667659944504933153856730050582382843916594391 : Int) * 250125677047751510820049 * (121263701596721139089779237787477301561220029513355021029786517262635530623913326461911371868707720243803526579050107705066592672402874777126783925878784 : Int) = (11083908721039078744377379815819078133472993119602214192496344300417344191883909931567624358266667659944504933153856730050582382843916594391 : Int) * 122469741691817730776816019459742726657586545665972578794347782439440030628816408480111983931293518776023557199662049342994109234655719635768648481231657 * (247662524997575154597888 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G023082P07LogY) * q11EdgeS001G023082P07LogP6) / ((1 : Rat) - (q11EdgeS001G023082P07LogY ^ 2))) = N3.frac (11083908721039078744377379815819078133472993119602214192496344300417344191883909931567624358266667659944504933153856730050582382843916594391) (121263701596721139089779237787477301561220029513355021029786517262635530623913326461911371868707720243803526579050107705066592672402874777126783925878784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (121263701596721139089779237787477301561220029513355021029786517262635530623913326461911371868707720243803526579050107705066592672402874777126783925878784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (60631850798360569544889618893738650780610014756677510514893258631317765311956663230955685934353860121901763289525053852533296336201437388563391962939392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (11083908721039078744377379815819078133472993119602214192496344300417344191883909931567624358266667659944504933153856730050582382843916594391 : Int) * (60631850798360569544889618893738650780610014756677510514893258631317765311956663230955685934353860121901763289525053852533296336201437388563391962939392 : Int) = (11083908721039078744377379815819078133472993119602214192496344300417344191883909931567624358266667659944504933153856730050582382843916594391 : Int) * 1 * 121263701596721139089779237787477301561220029513355021029786517262635530623913326461911371868707720243803526579050107705066592672402874777126783925878784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G023082P07LogY) * q11EdgeS001G023082P07LogP6) / ((1 : Rat) - (q11EdgeS001G023082P07LogY ^ 2)))) = N3.frac (11083908721039078744377379815819078133472993119602214192496344300417344191883909931567624358266667659944504933153856730050582382843916594391) (60631850798360569544889618893738650780610014756677510514893258631317765311956663230955685934353860121901763289525053852533296336201437388563391962939392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G023082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G023082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G023082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G023082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((900991017253 : Int) * 274877906944 - (225247754313 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G023082P07LogUp - q11EdgeS001G023082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900991017252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (225247754313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (900991017252 : Int) = (1 : Int) * 1099511627776 * (225247754313 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G023082P07LogUp - q11EdgeS001G023082P07LogDown) / q11EdgeS001G023082P07LogDown) = N3.frac (1) (900991017252) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1696577736323865250381887888267848445813979954195839771614189109747748248335151901122883644068860118013439306544623177075151142995745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (60631850798360569544889618893738650780610014756677510514893258631317765311956663230955685934353860121901763289525053852533296336201437388563391962939392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (23343262557368819274782503274089380550534855681320841548233904573057339645103315343917939084726236146932178866467145733225319089437553394596905905731665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-337832903987857391602029701400382480586293101382721895508411536944873580835031294315873040402041121223682420592585234172256486528744 : Int) * 60631850798360569544889618893738650780610014756677510514893258631317765311956663230955685934353860121901763289525053852533296336201437388563391962939392 - (11083908721039078744377379815819078133472993119602214192496344300417344191883909931567624358266667659944504933153856730050582382843916594391 : Int) * 1696577736323865250381887888267848445813979954195839771614189109747748248335151901122883644068860118013439306544623177075151142995745) * (23343262557368819274782503274089380550534855681320841548233904573057339645103315343917939084726236146932178866467145733225319089437553394596905905731665920 : Int) = (-4648252779387386103755120613578264510373382130241277440432240303629389748967548837635560748090044771682946592456437291963603876499689760608995321459601239 : Int) * 1696577736323865250381887888267848445813979954195839771614189109747748248335151901122883644068860118013439306544623177075151142995745 * 60631850798360569544889618893738650780610014756677510514893258631317765311956663230955685934353860121901763289525053852533296336201437388563391962939392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P07LogY) * q11EdgeS001G023082P07LogP6) / ((1 : Rat) - (q11EdgeS001G023082P07LogY ^ 2))))) = N3.frac (-4648252779387386103755120613578264510373382130241277440432240303629389748967548837635560748090044771682946592456437291963603876499689760608995321459601239) (23343262557368819274782503274089380550534855681320841548233904573057339645103315343917939084726236146932178866467145733225319089437553394596905905731665920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G023082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (23343262557368819274782503274089380550534855681320841548233904573057339645103315343917939084726236146932178866467145733225319089437553394596905905731665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2226186996209031989553690268906534247449384277469715266059294183068975414762813124076646717522262205785005461355890820810825261062388743838968840192000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4648252779387386103755120613578264510373382130241277440432240303629389748967548837635560748090044771682946592456437291963603876499689760608995321459601239 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 23343262557368819274782503274089380550534855681320841548233904573057339645103315343917939084726236146932178866467145733225319089437553394596905905731665920) * (2226186996209031989553690268906534247449384277469715266059294183068975414762813124076646717522262205785005461355890820810825261062388743838968840192000000000000000000000 : Int) = (1099783310634932477186028563156471159683656151605257427527767524676425192870012124148571563633192163031687633335362444531296977825145797335524060808245849945627012953689 : Int) * 23343262557368819274782503274089380550534855681320841548233904573057339645103315343917939084726236146932178866467145733225319089437553394596905905731665920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P07LogY) * q11EdgeS001G023082P07LogP6) / ((1 : Rat) - (q11EdgeS001G023082P07LogY ^ 2))))) + ((q11EdgeS001G023082P07LogK : Rat) * L2.lo)) = N3.frac (1099783310634932477186028563156471159683656151605257427527767524676425192870012124148571563633192163031687633335362444531296977825145797335524060808245849945627012953689) (2226186996209031989553690268906534247449384277469715266059294183068975414762813124076646717522262205785005461355890820810825261062388743838968840192000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1696577736323865250381887888267848445813979954195839771614189109747748248335151901122883644068860118013439306544623177075151142995745 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (60631850798360569544889618893738650780610014756677510514893258631317765311956663230955685934353860121901763289525053852533296336201437388563391962939392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23343262557368819274782503274089380550534855681320841548233904573057339645103315343917939084726236146932178866467145733225319089437553394596905905731665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-337832903987857391602029701400382480586293101382721895508411536944873580835031294315873040402041121223682420592585234172256486528744 : Int) * 60631850798360569544889618893738650780610014756677510514893258631317765311956663230955685934353860121901763289525053852533296336201437388563391962939392 + (11083908721039078744377379815819078133472993119602214192496344300417344191883909931567624358266667659944504933153856730050582382843916594391 : Int) * 1696577736323865250381887888267848445813979954195839771614189109747748248335151901122883644068860118013439306544623177075151142995745) * (23343262557368819274782503274089380550534855681320841548233904573057339645103315343917939084726236146932178866467145733225319089437553394596905905731665920 : Int) = (-4648252779378851494039920522945093927915201440078503235730146598701167563856227482607810137442737700927081258358280023165075406817550812174205505681920169 : Int) * 1696577736323865250381887888267848445813979954195839771614189109747748248335151901122883644068860118013439306544623177075151142995745 * 60631850798360569544889618893738650780610014756677510514893258631317765311956663230955685934353860121901763289525053852533296336201437388563391962939392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P07LogY) * q11EdgeS001G023082P07LogP6) / ((1 : Rat) - (q11EdgeS001G023082P07LogY ^ 2))))) = N3.frac (-4648252779378851494039920522945093927915201440078503235730146598701167563856227482607810137442737700927081258358280023165075406817550812174205505681920169) (23343262557368819274782503274089380550534855681320841548233904573057339645103315343917939084726236146932178866467145733225319089437553394596905905731665920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23343262557368819274782503274089380550534855681320841548233904573057339645103315343917939084726236146932178866467145733225319089437553394596905905731665920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900991017252 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (2593695839707646586086944808232153394503872853480093505359322730339704405011479482657548787191804016325797651829682859247257676604172599399656211747962880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4648252779378851494039920522945093927915201440078503235730146598701167563856227482607810137442737700927081258358280023165075406817550812174205505681920169 : Int) * 900991017252 + (1 : Int) * 23343262557368819274782503274089380550534855681320841548233904573057339645103315343917939084726236146932178866467145733225319089437553394596905905731665920) * (2593695839707646586086944808232153394503872853480093505359322730339704405011479482657548787191804016325797651829682859247257676604172599399656211747962880 : Int) = (-516472531039215896022160961802906313969501824734429061944190823145230351003906388522352923375113073563359030255565366599540694462125343142941848585040801 : Int) * 23343262557368819274782503274089380550534855681320841548233904573057339645103315343917939084726236146932178866467145733225319089437553394596905905731665920 * 900991017252 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P07LogY) * q11EdgeS001G023082P07LogP6) / ((1 : Rat) - (q11EdgeS001G023082P07LogY ^ 2))))) + ((q11EdgeS001G023082P07LogUp - q11EdgeS001G023082P07LogDown) / q11EdgeS001G023082P07LogDown)) = N3.frac (-516472531039215896022160961802906313969501824734429061944190823145230351003906388522352923375113073563359030255565366599540694462125343142941848585040801) (2593695839707646586086944808232153394503872853480093505359322730339704405011479482657548787191804016325797651829682859247257676604172599399656211747962880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G023082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (2593695839707646586086944808232153394503872853480093505359322730339704405011479482657548787191804016325797651829682859247257676604172599399656211747962880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (247354110689892443283743363211837138605487141941079474006588242563219490529201458230738524169140245087222829039543424534536140118043193759885426688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-516472531039215896022160961802906313969501824734429061944190823145230351003906388522352923375113073563359030255565366599540694462125343142941848585040801 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 2593695839707646586086944808232153394503872853480093505359322730339704405011479482657548787191804016325797651829682859247257676604172599399656211747962880) * (247354110689892443283743363211837138605487141941079474006588242563219490529201458230738524169140245087222829039543424534536140118043193759885426688000000000000000000000 : Int) = (122198145626468580156508404268827179074680991057945350930517210966266098678051456625404013913912364963825884685131553385874031950705100313024401973558463911697120806959 : Int) * 2593695839707646586086944808232153394503872853480093505359322730339704405011479482657548787191804016325797651829682859247257676604172599399656211747962880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P07LogY) * q11EdgeS001G023082P07LogP6) / ((1 : Rat) - (q11EdgeS001G023082P07LogY ^ 2))))) + ((q11EdgeS001G023082P07LogUp - q11EdgeS001G023082P07LogDown) / q11EdgeS001G023082P07LogDown)) + ((q11EdgeS001G023082P07LogK : Rat) * L2.hi)) = N3.frac (122198145626468580156508404268827179074680991057945350930517210966266098678051456625404013913912364963825884685131553385874031950705100313024401973558463911697120806959) (247354110689892443283743363211837138605487141941079474006588242563219490529201458230738524169140245087222829039543424534536140118043193759885426688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2226186996209031989553690268906534247449384277469715266059294183068975414762813124076646717522262205785005461355890820810825261062388743838968840192000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (543181925029 : Int) * 2226186996209031989553690268906534247449384277469715266059294183068975414762813124076646717522262205785005461355890820810825261062388743838968840192000000000000000000000 ≤ (1099783310634932477186028563156471159683656151605257427527767524676425192870012124148571563633192163031687633335362444531296977825145797335524060808245849945627012953689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1743738716242950625526089965502815397806218073973701279858506627663241620112925828660309656786234194362356972369889518985636385315205527449974711344998105667230094065664 rfl
  have hInt115 : (1099783310634932477186028563156471159683656151605257427527767524676425192870012124148571563633192163031687633335362444531296977825145797335524060808245849945627012953689 : Int) * 1099511627776 < ((543181925029 : Int)+1) * 2226186996209031989553690268906534247449384277469715266059294183068975414762813124076646717522262205785005461355890820810825261062388743838968840192000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 482448279966081364027600303403718849643166203496013986200787555405733794649887295416337060736028011422648488986001301825188875747183216388994128847001894332769905934335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P07LogY) * q11EdgeS001G023082P07LogP6) / ((1 : Rat) - (q11EdgeS001G023082P07LogY ^ 2))))) + ((q11EdgeS001G023082P07LogK : Rat) * L2.lo))) = N3.frac (543181925029) 1099511627776 := root129_rdn_cert (543181925029 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (247354110689892443283743363211837138605487141941079474006588242563219490529201458230738524169140245087222829039543424534536140118043193759885426688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((543181925032 : Int)-1) * 247354110689892443283743363211837138605487141941079474006588242563219490529201458230738524169140245087222829039543424534536140118043193759885426688000000000000000000000 < (122198145626468580156508404268827179074680991057945350930517210966266098678051456625404013913912364963825884685131553385874031950705100313024401973558463911697120806959 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100331021198381441066514765045469326972506470605006931042103399638677837100936277124418963297153047443257328014385382648947872816934493165550939324253625152008758493183 rfl
  have hInt119 : (122198145626468580156508404268827179074680991057945350930517210966266098678051456625404013913912364963825884685131553385874031950705100313024401973558463911697120806959 : Int) * 1099511627776 ≤ (543181925032 : Int) * 247354110689892443283743363211837138605487141941079474006588242563219490529201458230738524169140245087222829039543424534536140118043193759885426688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147023089491511002217228598166367811632980671336072542964484842924541653428265181106319560871987197643965501025158041885588267301108700594334487363746374847991241506816 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P07LogY) * q11EdgeS001G023082P07LogP6) / ((1 : Rat) - (q11EdgeS001G023082P07LogY ^ 2))))) + ((q11EdgeS001G023082P07LogUp - q11EdgeS001G023082P07LogDown) / q11EdgeS001G023082P07LogDown)) + ((q11EdgeS001G023082P07LogK : Rat) * L2.hi))) = N3.frac (543181925032) 1099511627776 := root129_rup_cert (543181925032 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G023082P07LogPositive.lo = N3.frac (543181925029) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G023082P07LogPositive.hi = N3.frac (67897740629) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (543181925029 : Int) * 1099511627776 = (543181925029 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G023082P07LogY) * q11EdgeS001G023082P07LogP6) / ((1 : Rat) - (q11EdgeS001G023082P07LogY ^ 2))))) + ((q11EdgeS001G023082P07LogK : Rat) * L2.lo))) = q11EdgeS001G023082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (543181925032 : Int) * 137438953472 = (67897740629 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G023082P07LogY * q11EdgeS001G023082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G023082P07LogY) * q11EdgeS001G023082P07LogP6) / ((1 : Rat) - (q11EdgeS001G023082P07LogY ^ 2))))) + ((q11EdgeS001G023082P07LogUp - q11EdgeS001G023082P07LogDown) / q11EdgeS001G023082P07LogDown)) + ((q11EdgeS001G023082P07LogK : Rat) * L2.hi))) = q11EdgeS001G023082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G023082P07LogValue : QI := ⟨((543181925029 : Rat) / 1099511627776), ((67897740629 : Rat) / 137438953472)⟩
theorem q11EdgeS001G023082P07LogValue_exact : logI q11EdgeS001G023082P07LogArgument = q11EdgeS001G023082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G023082P07LogArgument q11EdgeS001G023082P07LogK q11EdgeS001G023082P07LogPositive q11EdgeS001G023082P07LogValue q11EdgeS001G023082P07LogK_exact q11EdgeS001G023082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P07LogArgument = N3.frac (2512649247069102559824708495106833052649) (1533137961851773368627588096162562890625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1533137961851773368627588096162562890625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1533137961851773368627588096162562890624 rfl
  have hInt7 : (0 : Int) * 1533137961851773368627588096162562890625 < (2512649247069102559824708495106833052649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2512649247069102559824708495106833052648 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G023082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P07LogPositive.lo = N3.frac (543181925029) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G023082P07LogPositive.hi = N3.frac (67897740629) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G023082P07LogValue.lo = N3.frac (543181925029) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G023082P07LogValue.hi = N3.frac (67897740629) (137438953472) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (543181925029 : Int) * 1099511627776 = (543181925029 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G023082P07LogPositive.lo = q11EdgeS001G023082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (67897740629 : Int) * 137438953472 = (67897740629 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G023082P07LogPositive.hi = q11EdgeS001G023082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G023082P07AtanMagnitude : Rat := ((49936341713839397843 : Rat) / 4360163220312500000)
def q11EdgeS001G023082P07AtanReduced : Rat := ((4360163220312500000 : Rat) / 49936341713839397843)
def q11EdgeS001G023082P07AtanRatio : Rat := ((4360163220312500000 : Rat) / 49936341713839397843)
def q11EdgeS001G023082P07AtanDown : Rat := ((48001615609 : Rat) / 549755813888)
def q11EdgeS001G023082P07AtanUp : Rat := ((96003231219 : Rat) / 1099511627776)
def q11EdgeS001G023082P07AtanIndex : Nat := 0
theorem q11EdgeS001G023082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G023082P07AtanArgument = q11EdgeS001G023082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G023082P07AtanArgument = N3.frac (49936341713839397843) (4360163220312500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4360163220312500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4360163220312499999 rfl
  have hInt5 : (0 : Int) * 4360163220312500000 ≤ (49936341713839397843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49936341713839397843 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G023082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G023082P07AtanMagnitude = N3.frac (49936341713839397843) (4360163220312500000) := rfl
  have hInt8 : (4360163220312500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4360163220312500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49936341713839397843 : Int) * 4360163220312500000 = (49936341713839397843 : Int) * 4360163220312500000 := rfl
  have hBridge11 : q11EdgeS001G023082P07AtanArgument = q11EdgeS001G023082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G023082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G023082P07AtanMagnitude = q11EdgeS001G023082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G023082P07AtanMagnitude = N3.frac (49936341713839397843) (4360163220312500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4360163220312500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4360163220312499999 rfl
  have hInt5 : (1 : Int) * 4360163220312500000 < (49936341713839397843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45576178493526897842 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G023082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4360163220312500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (49936341713839397843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (49936341713839397843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4360163220312500000 * (49936341713839397843 : Int) = (4360163220312500000 : Int) * 1 * (49936341713839397843 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G023082P07AtanMagnitude) = N3.frac (4360163220312500000) (49936341713839397843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G023082P07AtanReduced = N3.frac (4360163220312500000) (49936341713839397843) := rfl
  have hInt14 : (49936341713839397843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (49936341713839397843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4360163220312500000 : Int) * 49936341713839397843 = (4360163220312500000 : Int) * 49936341713839397843 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G023082P07AtanMagnitude) = q11EdgeS001G023082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G023082P07AtanIndex_exact : atIdx q11EdgeS001G023082P07AtanReduced = q11EdgeS001G023082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G023082P07AtanReduced = N3.frac (4360163220312500000) (49936341713839397843) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (49936341713839397843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49936341713839397842 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (4360163220312500000 : Int) * 8 < (1 : Int) * 49936341713839397843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15055035951339397842 rfl
  have hBridge13 : q11EdgeS001G023082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G023082P07AtanIndex]
theorem q11EdgeS001G023082P07AtanRatio_exact : (q11EdgeS001G023082P07AtanReduced - (q11EdgeS001G023082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G023082P07AtanReduced * ((q11EdgeS001G023082P07AtanIndex : Rat) / 4)) = q11EdgeS001G023082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G023082P07AtanReduced = N3.frac (4360163220312500000) (49936341713839397843) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G023082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G023082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G023082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G023082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (49936341713839397843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49936341713839397843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4360163220312500000 : Int) * 1 - (0 : Int) * 49936341713839397843) * (49936341713839397843 : Int) = (4360163220312500000 : Int) * 49936341713839397843 * 1 := rfl
  have hBridge16 : (q11EdgeS001G023082P07AtanReduced - ((q11EdgeS001G023082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (4360163220312500000) (49936341713839397843) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (49936341713839397843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4360163220312500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 49936341713839397843 * 1 := rfl
  have hBridge22 : (q11EdgeS001G023082P07AtanReduced * ((q11EdgeS001G023082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G023082P07AtanReduced * ((q11EdgeS001G023082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (49936341713839397843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49936341713839397843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (4360163220312500000 : Int) * 1 * (49936341713839397843 : Int) = (4360163220312500000 : Int) * 49936341713839397843 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P07AtanReduced - ((q11EdgeS001G023082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P07AtanReduced * ((q11EdgeS001G023082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (4360163220312500000) (49936341713839397843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G023082P07AtanRatio = N3.frac (4360163220312500000) (49936341713839397843) := rfl
  have hInt35 : (49936341713839397843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49936341713839397843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (4360163220312500000 : Int) * 49936341713839397843 = (4360163220312500000 : Int) * 49936341713839397843 := rfl
  have hBridge38 : ((q11EdgeS001G023082P07AtanReduced - ((q11EdgeS001G023082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G023082P07AtanReduced * ((q11EdgeS001G023082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G023082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G023082P07AtanDown_exact : rdn q11EdgeS001G023082P07AtanRatio = q11EdgeS001G023082P07AtanDown := by
  have hBridge1 : q11EdgeS001G023082P07AtanRatio = N3.frac (4360163220312500000) (49936341713839397843) := rfl
  have hInt2 : 0 < (49936341713839397843 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96003231218 : Int) * 49936341713839397843 ≤ (4360163220312500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60880760580537226 rfl
  have hInt4 : (4360163220312500000 : Int) * 1099511627776 < ((96003231218 : Int)+1) * 49936341713839397843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49875460953258860616 rfl
  have hBridge5 : (rdn q11EdgeS001G023082P07AtanRatio) = N3.frac (96003231218) 1099511627776 := root129_rdn_cert (96003231218 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96003231218 : Int) * 549755813888 = (48001615609 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G023082P07AtanRatio) = q11EdgeS001G023082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G023082P07AtanUp_exact : rup q11EdgeS001G023082P07AtanRatio = q11EdgeS001G023082P07AtanUp := by
  have hBridge1 : q11EdgeS001G023082P07AtanRatio = N3.frac (4360163220312500000) (49936341713839397843) := rfl
  have hInt2 : 0 < (49936341713839397843 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96003231219 : Int)-1) * 49936341713839397843 < (4360163220312500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60880760580537225 rfl
  have hInt4 : (4360163220312500000 : Int) * 1099511627776 ≤ (96003231219 : Int) * 49936341713839397843 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49875460953258860617 rfl
  have hBridge5 : (rup q11EdgeS001G023082P07AtanRatio) = N3.frac (96003231219) 1099511627776 := root129_rup_cert (96003231219 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G023082P07AtanUp = N3.frac (96003231219) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96003231219 : Int) * 1099511627776 = (96003231219 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G023082P07AtanRatio) = q11EdgeS001G023082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G023082P07AtanH0 : Rat := ((8715684836690659131482463137279235841982691498946539032775870079290521421490789139576567405962381641793159647481005664117 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G023082P07AtanH1 : Rat := ((9593129130706397254219850380011266635082231987273305526950359653897328262186643685634487889217403 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G023082P07AtanH2 : Rat := ((19028071935980555539704662350005250042990042582704071628533799277824378517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G023082P07AtanH3 : Rat := ((8989753968784796671998157687751104815272983712479 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G023082P07AtanH4 : Rat := ((3303808608030562498474055 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G023082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G023082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G023082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G023082P07AtanP1 : Rat := ((2304155101074192440881 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G023082P07AtanP2 : Rat := ((5309130729806221983228698686245880680056161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G023082P07AtanP3 : Rat := ((12233060653352756491995391036582102309970612204812107800752317841 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G023082P07AtanP4 : Rat := ((28186869106172747252759607545901085642028764205745863118518244162633772209742114057921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G023082P07AtanP5 : Rat := ((64946918234298498789409992916369800470472464823765481031417868718827062958305463495007794134519262802268401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G023082P07AtanP6 : Rat := ((149647772948607369533762692236567693124709724902261593478835796006265708980756280108388439958103108973565829502076501733886901281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G023082P07AtanH6_exact : hsum (-q11EdgeS001G023082P07AtanDown ^ 2) 6 0 = q11EdgeS001G023082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48001615609 : Int) * (48001615609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2304155101074192440881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07AtanDown ^ 2) = (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) := pow_two q11EdgeS001G023082P07AtanDown
  have hBridge8 : (q11EdgeS001G023082P07AtanDown ^ 2) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P07AtanDown ^ 2)) = N3.frac (-2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G023082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G023082P07AtanH5_exact : hsum (-q11EdgeS001G023082P07AtanDown ^ 2) 5 1 = q11EdgeS001G023082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48001615609 : Int) * (48001615609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2304155101074192440881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07AtanDown ^ 2) = (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) := pow_two q11EdgeS001G023082P07AtanDown
  have hBridge8 : (q11EdgeS001G023082P07AtanDown ^ 2) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P07AtanDown ^ 2)) = N3.frac (-2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2304155101074192440881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH6)) = q11EdgeS001G023082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P07AtanDown ^ 2) 5 0 q11EdgeS001G023082P07AtanH6 q11EdgeS001G023082P07AtanH5 q11EdgeS001G023082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0dd5e478641c0d8a : q11EdgeS001G023082P07AtanH4 = N3.frac (3303808608030562498474055) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P07AtanH4_exact : hsum (-q11EdgeS001G023082P07AtanDown ^ 2) 4 2 = q11EdgeS001G023082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48001615609 : Int) * (48001615609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2304155101074192440881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07AtanDown ^ 2) = (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) := pow_two q11EdgeS001G023082P07AtanDown
  have hBridge8 : (q11EdgeS001G023082P07AtanDown ^ 2) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P07AtanDown ^ 2)) = N3.frac (-2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P07AtanH4 = N3.frac (3303808608030562498474055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0dd5e478641c0d8a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2304155101074192440881 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-2304155101074192440881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH5) = N3.frac (-2304155101074192440881) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-2304155101074192440881 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3303808608030562498474055 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH5)) = N3.frac (3303808608030562498474055) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3303808608030562498474055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3303808608030562498474055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH5)) = q11EdgeS001G023082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P07AtanDown ^ 2) 4 1 q11EdgeS001G023082P07AtanH5 q11EdgeS001G023082P07AtanH4 q11EdgeS001G023082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f5697a5a6e6f4f5e : q11EdgeS001G023082P07AtanH3 = N3.frac (8989753968784796671998157687751104815272983712479) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P07AtanH3_exact : hsum (-q11EdgeS001G023082P07AtanDown ^ 2) 3 3 = q11EdgeS001G023082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48001615609 : Int) * (48001615609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2304155101074192440881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07AtanDown ^ 2) = (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) := pow_two q11EdgeS001G023082P07AtanDown
  have hBridge8 : (q11EdgeS001G023082P07AtanDown ^ 2) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P07AtanDown ^ 2)) = N3.frac (-2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P07AtanH3 = N3.frac (8989753968784796671998157687751104815272983712479) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f5697a5a6e6f4f5e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P07AtanH4 = N3.frac (3303808608030562498474055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_0dd5e478641c0d8a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2304155101074192440881 : Int) * (3303808608030562498474055 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-7612487457166447769591744954413766978299842455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH4) = N3.frac (-7612487457166447769591744954413766978299842455) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-7612487457166447769591744954413766978299842455 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8989753968784796671998157687751104815272983712479 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH4)) = N3.frac (8989753968784796671998157687751104815272983712479) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8989753968784796671998157687751104815272983712479 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8989753968784796671998157687751104815272983712479 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH4)) = q11EdgeS001G023082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P07AtanDown ^ 2) 3 2 q11EdgeS001G023082P07AtanH4 q11EdgeS001G023082P07AtanH3 q11EdgeS001G023082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_62df4675ec7274f5 : q11EdgeS001G023082P07AtanH2 = N3.frac (19028071935980555539704662350005250042990042582704071628533799277824378517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P07AtanH2_exact : hsum (-q11EdgeS001G023082P07AtanDown ^ 2) 2 4 = q11EdgeS001G023082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48001615609 : Int) * (48001615609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2304155101074192440881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07AtanDown ^ 2) = (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) := pow_two q11EdgeS001G023082P07AtanDown
  have hBridge8 : (q11EdgeS001G023082P07AtanDown ^ 2) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P07AtanDown ^ 2)) = N3.frac (-2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P07AtanH2 = N3.frac (19028071935980555539704662350005250042990042582704071628533799277824378517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_62df4675ec7274f5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P07AtanH3 = N3.frac (8989753968784796671998157687751104815272983712479) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f5697a5a6e6f4f5e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2304155101074192440881 : Int) * (8989753968784796671998157687751104815272983712479 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-20713787464577455812896180045332902240886297630447980475343574109453999 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH3) = N3.frac (-20713787464577455812896180045332902240886297630447980475343574109453999) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-20713787464577455812896180045332902240886297630447980475343574109453999 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19028071935980555539704662350005250042990042582704071628533799277824378517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH3)) = N3.frac (19028071935980555539704662350005250042990042582704071628533799277824378517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19028071935980555539704662350005250042990042582704071628533799277824378517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19028071935980555539704662350005250042990042582704071628533799277824378517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH3)) = q11EdgeS001G023082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P07AtanDown ^ 2) 2 3 q11EdgeS001G023082P07AtanH3 q11EdgeS001G023082P07AtanH2 q11EdgeS001G023082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fa3b7cc01c0c3e28 : q11EdgeS001G023082P07AtanH1 = N3.frac (9593129130706397254219850380011266635082231987273305526950359653897328262186643685634487889217403) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P07AtanH1_exact : hsum (-q11EdgeS001G023082P07AtanDown ^ 2) 1 5 = q11EdgeS001G023082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48001615609 : Int) * (48001615609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2304155101074192440881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07AtanDown ^ 2) = (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) := pow_two q11EdgeS001G023082P07AtanDown
  have hBridge8 : (q11EdgeS001G023082P07AtanDown ^ 2) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P07AtanDown ^ 2)) = N3.frac (-2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P07AtanH1 = N3.frac (9593129130706397254219850380011266635082231987273305526950359653897328262186643685634487889217403) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fa3b7cc01c0c3e28
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P07AtanH2 = N3.frac (19028071935980555539704662350005250042990042582704071628533799277824378517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_62df4675ec7274f5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2304155101074192440881 : Int) * (19028071935980555539704662350005250042990042582704071628533799277824378517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-43843629014896281585813958370892319472938806952998962459144475144327141237730670914423088953477 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH2) = N3.frac (-43843629014896281585813958370892319472938806952998962459144475144327141237730670914423088953477) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-43843629014896281585813958370892319472938806952998962459144475144327141237730670914423088953477 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9593129130706397254219850380011266635082231987273305526950359653897328262186643685634487889217403 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH2)) = N3.frac (9593129130706397254219850380011266635082231987273305526950359653897328262186643685634487889217403) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9593129130706397254219850380011266635082231987273305526950359653897328262186643685634487889217403 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9593129130706397254219850380011266635082231987273305526950359653897328262186643685634487889217403 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH2)) = q11EdgeS001G023082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P07AtanDown ^ 2) 1 4 q11EdgeS001G023082P07AtanH2 q11EdgeS001G023082P07AtanH1 q11EdgeS001G023082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8c2495f239f792ae : q11EdgeS001G023082P07AtanH0 = N3.frac (8715684836690659131482463137279235841982691498946539032775870079290521421490789139576567405962381641793159647481005664117) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P07AtanH0_exact : hsum (-q11EdgeS001G023082P07AtanDown ^ 2) 0 6 = q11EdgeS001G023082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48001615609 : Int) * (48001615609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2304155101074192440881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G023082P07AtanDown ^ 2) = (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) := pow_two q11EdgeS001G023082P07AtanDown
  have hBridge8 : (q11EdgeS001G023082P07AtanDown ^ 2) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G023082P07AtanDown ^ 2)) = N3.frac (-2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G023082P07AtanH0 = N3.frac (8715684836690659131482463137279235841982691498946539032775870079290521421490789139576567405962381641793159647481005664117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8c2495f239f792ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G023082P07AtanH1 = N3.frac (9593129130706397254219850380011266635082231987273305526950359653897328262186643685634487889217403) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fa3b7cc01c0c3e28
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2304155101074192440881 : Int) * (9593129130706397254219850380011266635082231987273305526950359653897328262186643685634487889217403 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-22104057421780578632536795328611955431791481671878420308343466035009838556432285610660278720897250712118175649433852043 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH1) = N3.frac (-22104057421780578632536795328611955431791481671878420308343466035009838556432285610660278720897250712118175649433852043) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-22104057421780578632536795328611955431791481671878420308343466035009838556432285610660278720897250712118175649433852043 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8715684836690659131482463137279235841982691498946539032775870079290521421490789139576567405962381641793159647481005664117 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH1)) = N3.frac (8715684836690659131482463137279235841982691498946539032775870079290521421490789139576567405962381641793159647481005664117) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8715684836690659131482463137279235841982691498946539032775870079290521421490789139576567405962381641793159647481005664117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8715684836690659131482463137279235841982691498946539032775870079290521421490789139576567405962381641793159647481005664117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G023082P07AtanDown ^ 2)) * q11EdgeS001G023082P07AtanH1)) = q11EdgeS001G023082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G023082P07AtanDown ^ 2) 0 5 q11EdgeS001G023082P07AtanH1 q11EdgeS001G023082P07AtanH0 q11EdgeS001G023082P07AtanH1_exact hBridge33
theorem q11EdgeS001G023082P07AtanP0_exact : (q11EdgeS001G023082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G023082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G023082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G023082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_facc3538d673f5d1 : q11EdgeS001G023082P07AtanP1 = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P07AtanP1_exact : (q11EdgeS001G023082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G023082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G023082P07AtanP1 = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_facc3538d673f5d1
  have hBridge2 : q11EdgeS001G023082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48001615609 : Int) * (48001615609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2304155101074192440881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P07AtanDown ^ 2) = (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) := pow_two q11EdgeS001G023082P07AtanDown
  have hBridge10 : (q11EdgeS001G023082P07AtanDown ^ 2) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2304155101074192440881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2304155101074192440881 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P07AtanP0 * (q11EdgeS001G023082P07AtanDown ^ 2)) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2304155101074192440881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2304155101074192440881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P07AtanP0 * (q11EdgeS001G023082P07AtanDown ^ 2)) = q11EdgeS001G023082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P07AtanDown ^ 2) 0 q11EdgeS001G023082P07AtanP0 q11EdgeS001G023082P07AtanP1 q11EdgeS001G023082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_21f252ddd3deb9b0 : q11EdgeS001G023082P07AtanP2 = N3.frac (5309130729806221983228698686245880680056161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P07AtanP2_exact : (q11EdgeS001G023082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G023082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G023082P07AtanP2 = N3.frac (5309130729806221983228698686245880680056161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_21f252ddd3deb9b0
  have hBridge2 : q11EdgeS001G023082P07AtanP1 = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_facc3538d673f5d1
  have hBridge3 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48001615609 : Int) * (48001615609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2304155101074192440881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P07AtanDown ^ 2) = (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) := pow_two q11EdgeS001G023082P07AtanDown
  have hBridge10 : (q11EdgeS001G023082P07AtanDown ^ 2) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2304155101074192440881 : Int) * (2304155101074192440881 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5309130729806221983228698686245880680056161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P07AtanP1 * (q11EdgeS001G023082P07AtanDown ^ 2)) = N3.frac (5309130729806221983228698686245880680056161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5309130729806221983228698686245880680056161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5309130729806221983228698686245880680056161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P07AtanP1 * (q11EdgeS001G023082P07AtanDown ^ 2)) = q11EdgeS001G023082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P07AtanDown ^ 2) 1 q11EdgeS001G023082P07AtanP1 q11EdgeS001G023082P07AtanP2 q11EdgeS001G023082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f4bceb6b896bdc5c : q11EdgeS001G023082P07AtanP3 = N3.frac (12233060653352756491995391036582102309970612204812107800752317841) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P07AtanP3_exact : (q11EdgeS001G023082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G023082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G023082P07AtanP3 = N3.frac (12233060653352756491995391036582102309970612204812107800752317841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f4bceb6b896bdc5c
  have hBridge2 : q11EdgeS001G023082P07AtanP2 = N3.frac (5309130729806221983228698686245880680056161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_21f252ddd3deb9b0
  have hBridge3 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48001615609 : Int) * (48001615609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2304155101074192440881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P07AtanDown ^ 2) = (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) := pow_two q11EdgeS001G023082P07AtanDown
  have hBridge10 : (q11EdgeS001G023082P07AtanDown ^ 2) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5309130729806221983228698686245880680056161 : Int) * (2304155101074192440881 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12233060653352756491995391036582102309970612204812107800752317841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P07AtanP2 * (q11EdgeS001G023082P07AtanDown ^ 2)) = N3.frac (12233060653352756491995391036582102309970612204812107800752317841) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12233060653352756491995391036582102309970612204812107800752317841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12233060653352756491995391036582102309970612204812107800752317841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P07AtanP2 * (q11EdgeS001G023082P07AtanDown ^ 2)) = q11EdgeS001G023082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P07AtanDown ^ 2) 2 q11EdgeS001G023082P07AtanP2 q11EdgeS001G023082P07AtanP3 q11EdgeS001G023082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2019f46b5240276f : q11EdgeS001G023082P07AtanP4 = N3.frac (28186869106172747252759607545901085642028764205745863118518244162633772209742114057921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P07AtanP4_exact : (q11EdgeS001G023082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G023082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G023082P07AtanP4 = N3.frac (28186869106172747252759607545901085642028764205745863118518244162633772209742114057921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2019f46b5240276f
  have hBridge2 : q11EdgeS001G023082P07AtanP3 = N3.frac (12233060653352756491995391036582102309970612204812107800752317841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f4bceb6b896bdc5c
  have hBridge3 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48001615609 : Int) * (48001615609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2304155101074192440881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P07AtanDown ^ 2) = (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) := pow_two q11EdgeS001G023082P07AtanDown
  have hBridge10 : (q11EdgeS001G023082P07AtanDown ^ 2) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12233060653352756491995391036582102309970612204812107800752317841 : Int) * (2304155101074192440881 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (28186869106172747252759607545901085642028764205745863118518244162633772209742114057921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P07AtanP3 * (q11EdgeS001G023082P07AtanDown ^ 2)) = N3.frac (28186869106172747252759607545901085642028764205745863118518244162633772209742114057921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28186869106172747252759607545901085642028764205745863118518244162633772209742114057921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (28186869106172747252759607545901085642028764205745863118518244162633772209742114057921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P07AtanP3 * (q11EdgeS001G023082P07AtanDown ^ 2)) = q11EdgeS001G023082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P07AtanDown ^ 2) 3 q11EdgeS001G023082P07AtanP3 q11EdgeS001G023082P07AtanP4 q11EdgeS001G023082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1d67562f4436beab : q11EdgeS001G023082P07AtanP5 = N3.frac (64946918234298498789409992916369800470472464823765481031417868718827062958305463495007794134519262802268401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P07AtanP5_exact : (q11EdgeS001G023082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G023082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G023082P07AtanP5 = N3.frac (64946918234298498789409992916369800470472464823765481031417868718827062958305463495007794134519262802268401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d67562f4436beab
  have hBridge2 : q11EdgeS001G023082P07AtanP4 = N3.frac (28186869106172747252759607545901085642028764205745863118518244162633772209742114057921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2019f46b5240276f
  have hBridge3 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48001615609 : Int) * (48001615609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2304155101074192440881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P07AtanDown ^ 2) = (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) := pow_two q11EdgeS001G023082P07AtanDown
  have hBridge10 : (q11EdgeS001G023082P07AtanDown ^ 2) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28186869106172747252759607545901085642028764205745863118518244162633772209742114057921 : Int) * (2304155101074192440881 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (64946918234298498789409992916369800470472464823765481031417868718827062958305463495007794134519262802268401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P07AtanP4 * (q11EdgeS001G023082P07AtanDown ^ 2)) = N3.frac (64946918234298498789409992916369800470472464823765481031417868718827062958305463495007794134519262802268401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64946918234298498789409992916369800470472464823765481031417868718827062958305463495007794134519262802268401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (64946918234298498789409992916369800470472464823765481031417868718827062958305463495007794134519262802268401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P07AtanP4 * (q11EdgeS001G023082P07AtanDown ^ 2)) = q11EdgeS001G023082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P07AtanDown ^ 2) 4 q11EdgeS001G023082P07AtanP4 q11EdgeS001G023082P07AtanP5 q11EdgeS001G023082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_28df47d785cc35cd : q11EdgeS001G023082P07AtanP6 = N3.frac (149647772948607369533762692236567693124709724902261593478835796006265708980756280108388439958103108973565829502076501733886901281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P07AtanP6_exact : (q11EdgeS001G023082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G023082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G023082P07AtanP6 = N3.frac (149647772948607369533762692236567693124709724902261593478835796006265708980756280108388439958103108973565829502076501733886901281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_28df47d785cc35cd
  have hBridge2 : q11EdgeS001G023082P07AtanP5 = N3.frac (64946918234298498789409992916369800470472464823765481031417868718827062958305463495007794134519262802268401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1d67562f4436beab
  have hBridge3 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48001615609 : Int) * (48001615609 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2304155101074192440881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G023082P07AtanDown ^ 2) = (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanDown) := pow_two q11EdgeS001G023082P07AtanDown
  have hBridge10 : (q11EdgeS001G023082P07AtanDown ^ 2) = N3.frac (2304155101074192440881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64946918234298498789409992916369800470472464823765481031417868718827062958305463495007794134519262802268401 : Int) * (2304155101074192440881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (149647772948607369533762692236567693124709724902261593478835796006265708980756280108388439958103108973565829502076501733886901281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G023082P07AtanP5 * (q11EdgeS001G023082P07AtanDown ^ 2)) = N3.frac (149647772948607369533762692236567693124709724902261593478835796006265708980756280108388439958103108973565829502076501733886901281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149647772948607369533762692236567693124709724902261593478835796006265708980756280108388439958103108973565829502076501733886901281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (149647772948607369533762692236567693124709724902261593478835796006265708980756280108388439958103108973565829502076501733886901281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G023082P07AtanP5 * (q11EdgeS001G023082P07AtanDown ^ 2)) = q11EdgeS001G023082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G023082P07AtanDown ^ 2) 5 q11EdgeS001G023082P07AtanP5 q11EdgeS001G023082P07AtanP6 q11EdgeS001G023082P07AtanP5_exact hBridge19
def q11EdgeS001G023082P07AtanSeries : QI := ⟨((1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231 : Rat) / (45045 * 2 ^ 507)), ((1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G023082P07AtanShifted : QI := ⟨((1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231 : Rat) / (45045 * 2 ^ 507)), ((1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G023082P07AtanPositive : QI := ⟨((534110830758649524097480887782617801117631013427063076720719108755092116798963608164147368174087242897484881993602048172782362749580272570858515039380459357121671624319971 : Rat) / (859165191650390625 * 2 ^ 507)), ((534110830758977878090529547072206775084285072060373693036712624995898234635641855846968802319785403259417734990661607861110408322653817061281821764192269784773187536493597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G023082P07AtanValue : QI := ⟨((815674227567 : Rat) / 549755813888), ((50979639223 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_5e6e952cfc9ecd75 : q11EdgeS001G023082P07AtanSeries.lo = N3.frac (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ddb4ed00a533e8a1 : q11EdgeS001G023082P07AtanSeries.hi = N3.frac (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P07AtanSeries_exact : atser q11EdgeS001G023082P07AtanRatio = q11EdgeS001G023082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G023082P07AtanRatio q11EdgeS001G023082P07AtanDown q11EdgeS001G023082P07AtanUp q11EdgeS001G023082P07AtanH0 q11EdgeS001G023082P07AtanP6 q11EdgeS001G023082P07AtanSeries
    q11EdgeS001G023082P07AtanDown_exact q11EdgeS001G023082P07AtanUp_exact q11EdgeS001G023082P07AtanH0_exact q11EdgeS001G023082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P07AtanDown = N3.frac (48001615609) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G023082P07AtanUp = N3.frac (96003231219) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G023082P07AtanH0 = N3.frac (8715684836690659131482463137279235841982691498946539032775870079290521421490789139576567405962381641793159647481005664117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_8c2495f239f792ae
  have hBridge7 : q11EdgeS001G023082P07AtanP6 = N3.frac (149647772948607369533762692236567693124709724902261593478835796006265708980756280108388439958103108973565829502076501733886901281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_28df47d785cc35cd
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (48001615609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48001615609 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G023082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (48001615609 : Int) * (8715684836690659131482463137279235841982691498946539032775870079290521421490789139576567405962381641793159647481005664117 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (418366953300014959270266985840190076984108621763663795092221967796627960711581132012026237644684498283513578883953179017695998402253 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanH0) = N3.frac (418366953300014959270266985840190076984108621763663795092221967796627960711581132012026237644684498283513578883953179017695998402253) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48001615609 : Int) * (149647772948607369533762692236567693124709724902261593478835796006265708980756280108388439958103108973565829502076501733886901281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (7183334873821959464224294300164690898880188314462496104934896956722303918012122135875594751328041501736945489815908103541461044770691695129 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanP6) = N3.frac (7183334873821959464224294300164690898880188314462496104934896956722303918012122135875594751328041501736945489815908103541461044770691695129) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (7183334873821959464224294300164690898880188314462496104934896956722303918012122135875594751328041501736945489815908103541461044770691695129 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (7183334873821959464224294300164690898880188314462496104934896956722303918012122135875594751328041501736945489815908103541461044770691695129 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanP6) / (13 : Rat)) = N3.frac (7183334873821959464224294300164690898880188314462496104934896956722303918012122135875594751328041501736945489815908103541461044770691695129) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((418366953300014959270266985840190076984108621763663795092221967796627960711581132012026237644684498283513578883953179017695998402253 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (7183334873821959464224294300164690898880188314462496104934896956722303918012122135875594751328041501736945489815908103541461044770691695129 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanH0) - ((q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanP6) / (13 : Rat))) = N3.frac (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((418366953300014959270266985840190076984108621763663795092221967796627960711581132012026237644684498283513578883953179017695998402253 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (7183334873821959464224294300164690898880188314462496104934896956722303918012122135875594751328041501736945489815908103541461044770691695129 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1643767488733186476137687835464398824432445200233778446757604860070974098330244379268179315988483559175031313164104717414423926204238784278711234561100719201 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanH0) + ((q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanP6) / (13 : Rat))) = N3.frac (1643767488733186476137687835464398824432445200233778446757604860070974098330244379268179315988483559175031313164104717414423926204238784278711234561100719201) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((96003231219 : Int) * 549755813888 - (48001615609 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G023082P07AtanUp - q11EdgeS001G023082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((1643767488733186476137687835464398824432445200233778446757604860070974098330244379268179315988483559175031313164104717414423926204238784278711234561100719201 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanH0) + ((q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P07AtanUp - q11EdgeS001G023082P07AtanDown)) = N3.frac (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G023082P07AtanSeries.lo = N3.frac (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e6e952cfc9ecd75
  have hBridge52 : q11EdgeS001G023082P07AtanSeries.hi = N3.frac (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ddb4ed00a533e8a1
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanH0) - ((q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanP6) / (13 : Rat))) = q11EdgeS001G023082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanH0) + ((q11EdgeS001G023082P07AtanDown * q11EdgeS001G023082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G023082P07AtanUp - q11EdgeS001G023082P07AtanDown)) = q11EdgeS001G023082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_aac490edb4b9f9d9 : q11EdgeS001G023082P07AtanShifted.lo = N3.frac (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1736028a80a5bb00 : q11EdgeS001G023082P07AtanShifted.hi = N3.frac (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P07AtanShifted_exact : atanS q11EdgeS001G023082P07AtanReduced = q11EdgeS001G023082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G023082P07AtanReduced q11EdgeS001G023082P07AtanRatio q11EdgeS001G023082P07AtanIndex q11EdgeS001G023082P07AtanSeries q11EdgeS001G023082P07AtanShifted
    q11EdgeS001G023082P07AtanIndex_exact q11EdgeS001G023082P07AtanRatio_exact q11EdgeS001G023082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P07AtanSeries.lo = N3.frac (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e6e952cfc9ecd75
  have hBridge5 : q11EdgeS001G023082P07AtanSeries.hi = N3.frac (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ddb4ed00a533e8a1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G023082P07AtanSeries.lo) = N3.frac (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G023082P07AtanSeries.hi) = N3.frac (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G023082P07AtanShifted.lo = N3.frac (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aac490edb4b9f9d9
  have hBridge17 : q11EdgeS001G023082P07AtanShifted.hi = N3.frac (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1736028a80a5bb00
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G023082P07AtanSeries.lo) = q11EdgeS001G023082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G023082P07AtanSeries.hi) = q11EdgeS001G023082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G023082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8f16cec378f10fa7 : q11EdgeS001G023082P07AtanPositive.lo = N3.frac (534110830758649524097480887782617801117631013427063076720719108755092116798963608164147368174087242897484881993602048172782362749580272570858515039380459357121671624319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ae075ead895805d0 : q11EdgeS001G023082P07AtanPositive.hi = N3.frac (534110830758977878090529547072206775084285072060373693036712624995898234635641855846968802319785403259417734990661607861110408322653817061281821764192269784773187536493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G023082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G023082P07AtanPositive_exact : atanP q11EdgeS001G023082P07AtanMagnitude = q11EdgeS001G023082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G023082P07AtanMagnitude q11EdgeS001G023082P07AtanReduced q11EdgeS001G023082P07AtanShifted q11EdgeS001G023082P07AtanPositive
    q11EdgeS001G023082P07AtanReduced_exact q11EdgeS001G023082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P07AtanMagnitude = N3.frac (49936341713839397843) (4360163220312500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4360163220312500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4360163220312499999 rfl
  have hInt7 : (1 : Int) * 4360163220312500000 < (49936341713839397843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45576178493526897842 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G023082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G023082P07AtanShifted.lo = N3.frac (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_aac490edb4b9f9d9
  have hBridge24 : q11EdgeS001G023082P07AtanShifted.hi = N3.frac (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1736028a80a5bb00
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1643767488750351901363393874290397853633621125068061357321123369041976384126914895622566076530270569479290956211088897603921455663262887558065914835956900961 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (534110830758649524097480887782617801117631013427063076720719108755092116798963608164147368174087242897484881993602048172782362749580272570858515039380459357121671624319971 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P07AtanShifted.hi) = N3.frac (534110830758649524097480887782617801117631013427063076720719108755092116798963608164147368174087242897484881993602048172782362749580272570858515039380459357121671624319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (1643767488733136695627012249285311750072945058925849207052585634972966899494334293702027491982081941303404609836497680382179501961081241953670973667653475231 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (534110830758977878090529547072206775084285072060373693036712624995898234635641855846968802319785403259417734990661607861110408322653817061281821764192269784773187536493597 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P07AtanShifted.lo) = N3.frac (534110830758977878090529547072206775084285072060373693036712624995898234635641855846968802319785403259417734990661607861110408322653817061281821764192269784773187536493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G023082P07AtanPositive.lo = N3.frac (534110830758649524097480887782617801117631013427063076720719108755092116798963608164147368174087242897484881993602048172782362749580272570858515039380459357121671624319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f16cec378f10fa7
  have hBridge46 : q11EdgeS001G023082P07AtanPositive.hi = N3.frac (534110830758977878090529547072206775084285072060373693036712624995898234635641855846968802319785403259417734990661607861110408322653817061281821764192269784773187536493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae075ead895805d0
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (534110830758649524097480887782617801117631013427063076720719108755092116798963608164147368174087242897484881993602048172782362749580272570858515039380459357121671624319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (534110830758649524097480887782617801117631013427063076720719108755092116798963608164147368174087242897484881993602048172782362749580272570858515039380459357121671624319971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G023082P07AtanShifted.hi) = q11EdgeS001G023082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (534110830758977878090529547072206775084285072060373693036712624995898234635641855846968802319785403259417734990661607861110408322653817061281821764192269784773187536493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (534110830758977878090529547072206775084285072060373693036712624995898234635641855846968802319785403259417734990661607861110408322653817061281821764192269784773187536493597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G023082P07AtanShifted.lo) = q11EdgeS001G023082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G023082P07AtanValue_exact : atanI q11EdgeS001G023082P07AtanArgument = q11EdgeS001G023082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G023082P07AtanArgument q11EdgeS001G023082P07AtanMagnitude q11EdgeS001G023082P07AtanPositive q11EdgeS001G023082P07AtanValue
    q11EdgeS001G023082P07AtanMagnitude_exact q11EdgeS001G023082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P07AtanArgument = N3.frac (49936341713839397843) (4360163220312500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4360163220312500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4360163220312499999 rfl
  have hInt7 : (0 : Int) * 4360163220312500000 ≤ (49936341713839397843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49936341713839397843 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G023082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G023082P07AtanPositive.lo = N3.frac (534110830758649524097480887782617801117631013427063076720719108755092116798963608164147368174087242897484881993602048172782362749580272570858515039380459357121671624319971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8f16cec378f10fa7
  have hBridge10 : q11EdgeS001G023082P07AtanPositive.hi = N3.frac (534110830758977878090529547072206775084285072060373693036712624995898234635641855846968802319785403259417734990661607861110408322653817061281821764192269784773187536493597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ae075ead895805d0
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1631348455134 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (534110830758649524097480887782617801117631013427063076720719108755092116798963608164147368174087242897484881993602048172782362749580272570858515039380459357121671624319971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 112081571285390282828558561180055361747327857785077940727867563197433033353780002880534737924463288739556408479895783059452942853441744341797630433782865742201263275114496 rfl
  have hInt13 : (534110830758649524097480887782617801117631013427063076720719108755092116798963608164147368174087242897484881993602048172782362749580272570858515039380459357121671624319971 : Int) * 1099511627776 < ((1631348455134 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 247903487144008424531656599692989569433332886755961740527686293433158633782569033556762384411523900613133266047755445941060219551610520135954282469692334257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G023082P07AtanPositive.lo) = N3.frac (1631348455134) 1099511627776 := root129_rdn_cert (1631348455134 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1631348455136 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (534110830758977878090529547072206775084285072060373693036712624995898234635641855846968802319785403259417734990661607861110408322653817061281821764192269784773187536493597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 113125546239672339738739936364501982754968754663853684062940723592209192727726176322609863105948603795543348487645169981743438475675900150406688106956607210190240871350271 rfl
  have hInt17 : (534110830758977878090529547072206775084285072060373693036712624995898234635641855846968802319785403259417734990661607861110408322653817061281821764192269784773187536493597 : Int) * 1099511627776 ≤ (1631348455136 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 246859512189726367621475224508542948425691989877185997192613133038382474408622860114687259230038585557146326040006059018769723929376364327345224796518592789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G023082P07AtanPositive.hi) = N3.frac (1631348455136) 1099511627776 := root129_rup_cert (1631348455136 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G023082P07AtanValue.lo = N3.frac (815674227567) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G023082P07AtanValue.hi = N3.frac (50979639223) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1631348455134 : Int) * 549755813888 = (815674227567 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G023082P07AtanPositive.lo) = q11EdgeS001G023082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1631348455136 : Int) * 34359738368 = (50979639223 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G023082P07AtanPositive.hi) = q11EdgeS001G023082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G023082P07 : EV := ⟨⟨((-874220827447 : Rat) / 1099511627776), ((-218555206861 : Rat) / 274877906944)⟩, ⟨((543181925029 : Rat) / 2199023255552), ((67897740629 : Rat) / 274877906944)⟩, ⟨((815674227567 : Rat) / 549755813888), ((50979639223 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS001G023082P07AtU_exact : edge q11EdgeS001G023082P07U q11EdgeS001G023082Y = q11EdgeS001G023082P07 := by
  refine q11Edge082_exact q11EdgeS001G023082P07U q11EdgeS001G023082Y q11EdgeS001G023082P07LogArgument q11EdgeS001G023082P07AtanArgument q11EdgeS001G023082P07LogValue q11EdgeS001G023082P07AtanValue q11EdgeS001G023082P07
    q11EdgeS001G023082P07LogArgument_exact q11EdgeS001G023082P07AtanArgument_exact q11EdgeS001G023082P07LogValue_exact q11EdgeS001G023082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G023082P07U = N3.frac (49936341713839397843) (39155305666688050625) := rfl
  have hBridge5 : q11EdgeS001G023082Y = N3.frac (6976261152500000) (62648489066700881) := rfl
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
  have hInt17 : 0 < (39155305666688050625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39155305666688050624 rfl
  have hInt18 : (0 : Int) * 39155305666688050625 ≤ (49936341713839397843 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 49936341713839397843 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G023082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62648489066700881 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62648489066700880 rfl
  have hInt22 : (0 : Int) * 62648489066700881 ≤ (6976261152500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6976261152500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G023082P07LogValue.lo = N3.frac (543181925029) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G023082P07LogValue.hi = N3.frac (67897740629) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (543181925029 : Int) * (2199023255552 : Int) = (543181925029 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P07LogValue.lo) = N3.frac (543181925029) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (67897740629 : Int) * (274877906944 : Int) = (67897740629 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P07LogValue.hi) = N3.frac (67897740629) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G023082P07AtanValue.lo = N3.frac (815674227567) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G023082P07AtanValue.hi = N3.frac (50979639223) (34359738368) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((543181925029 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1655841330523 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1655841330523) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39155305666688050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86103427739294030883004088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (49936341713839397843 : Int) * (-1655841330523 : Int) * (86103427739294030883004088320000 : Int) = (-82686658504895014647090256261889 : Int) * 39155305666688050625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P07LogValue.lo) - (1 : Rat))) = N3.frac (-82686658504895014647090256261889) (86103427739294030883004088320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076292846741175386037551104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6976261152500000 : Int) * (815674227567 : Int) * (1076292846741175386037551104 : Int) = (177823638339722084092734375 : Int) * 62648489066700881 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G023082Y * q11EdgeS001G023082P07AtanValue.lo) = N3.frac (177823638339722084092734375) (1076292846741175386037551104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86103427739294030883004088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076292846741175386037551104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86103427739294030883004088320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-82686658504895014647090256261889 : Int) * 1076292846741175386037551104 + (177823638339722084092734375 : Int) * 86103427739294030883004088320000) * (86103427739294030883004088320000 : Int) = (-68460767437717247919671506261889 : Int) * 86103427739294030883004088320000 * 1076292846741175386037551104 := rfl
  have hBridge57 : ((q11EdgeS001G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P07AtanValue.lo)) = N3.frac (-68460767437717247919671506261889) (86103427739294030883004088320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((67897740629 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-206980166315 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P07LogValue.hi) - (1 : Rat)) = N3.frac (-206980166315) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39155305666688050625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2152585693482350772075102208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (49936341713839397843 : Int) * (-206980166315 : Int) * (2152585693482350772075102208000 : Int) = (-2067166462618630140548718451709 : Int) * 39155305666688050625 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P07LogValue.hi) - (1 : Rat))) = N3.frac (-2067166462618630140548718451709) (2152585693482350772075102208000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62648489066700881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (67268302921323461627346944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6976261152500000 : Int) * (50979639223 : Int) * (67268302921323461627346944 : Int) = (11113977396246255765859375 : Int) * 62648489066700881 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS001G023082Y * q11EdgeS001G023082P07AtanValue.hi) = N3.frac (11113977396246255765859375) (67268302921323461627346944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2152585693482350772075102208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (67268302921323461627346944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2152585693482350772075102208000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2067166462618630140548718451709 : Int) * 67268302921323461627346944 + (11113977396246255765859375 : Int) * 2152585693482350772075102208000) * (2152585693482350772075102208000 : Int) = (-1711519185938749956041218451709 : Int) * 2152585693482350772075102208000 * 67268302921323461627346944 := rfl
  have hBridge77 : ((q11EdgeS001G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P07AtanValue.hi)) = N3.frac (-1711519185938749956041218451709) (2152585693482350772075102208000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86103427739294030883004088320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-874220827447 : Int) * 86103427739294030883004088320000 ≤ (-68460767437717247919671506261889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29932316378838598978916776411136 rfl
  have hInt80 : (-68460767437717247919671506261889 : Int) * 1099511627776 < ((-874220827447 : Int)+1) * 86103427739294030883004088320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 56171111360455431904087311908863 rfl
  have hBridge81 : (rdn ((q11EdgeS001G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P07AtanValue.lo))) = N3.frac (-874220827447) 1099511627776 := root129_rdn_cert (-874220827447 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2152585693482350772075102208000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-874220827444 : Int)-1) * 2152585693482350772075102208000 < (-1711519185938749956041218451709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1040460665701907171737459490815 rfl
  have hInt84 : (-1711519185938749956041218451709 : Int) * 1099511627776 ≤ (-874220827444 : Int) * 2152585693482350772075102208000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1112125027780443600337642717184 rfl
  have hBridge85 : (rup ((q11EdgeS001G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P07AtanValue.hi))) = N3.frac (-874220827444) 1099511627776 := root129_rup_cert (-874220827444 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G023082P07.g.lo = N3.frac (-874220827447) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-874220827447 : Int) * 1099511627776 = (-874220827447 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P07AtanValue.lo))) = q11EdgeS001G023082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G023082P07.g.hi = N3.frac (-218555206861) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-874220827444 : Int) * 274877906944 = (-218555206861 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G023082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G023082Y * q11EdgeS001G023082P07AtanValue.hi))) = q11EdgeS001G023082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G023082P07.l.lo = N3.frac (543181925029) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (543181925029 : Int) * 2199023255552 = (543181925029 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P07LogValue.lo) = q11EdgeS001G023082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G023082P07.l.hi = N3.frac (67897740629) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (67897740629 : Int) * 274877906944 = (67897740629 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G023082P07LogValue.hi) = q11EdgeS001G023082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G023082P07.a.lo = N3.frac (815674227567) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (815674227567 : Int) * 549755813888 = (815674227567 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G023082P07AtanValue.lo = q11EdgeS001G023082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G023082P07.a.hi = N3.frac (50979639223) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (50979639223 : Int) * 34359738368 = (50979639223 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS001G023082P07AtanValue.hi = q11EdgeS001G023082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G023082P07_exact : edge (q11EdgeS001G023082X - pinnedEdge 7) q11EdgeS001G023082Y = q11EdgeS001G023082P07 := by
  rw [q11EdgeS001G023082P07U_exact]
  exact q11EdgeS001G023082P07AtU_exact

end Li2Lean.P0.Q11Data
end
