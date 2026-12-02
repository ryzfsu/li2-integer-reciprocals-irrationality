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
def q11EdgeS001G016082P03U : Rat := ((34764500255791495239 : Rat) / 19567974063736461250)
def q11EdgeS001G016082P03LogArgument : Rat := ((1212331897227121790267442692853359667121 : Rat) / 382905608959062837246351492672751562500)
def q11EdgeS001G016082P03AtanArgument : Rat := ((34764500255791495239 : Rat) / 1939437854687500000)
theorem q11EdgeS001G016082P03U_exact : q11EdgeS001G016082X - pinnedEdge 3 = q11EdgeS001G016082P03U := by
  have hBridge1 : q11EdgeS001G016082X = N3.frac (187977936182507134081) (78271896254945845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78271896254945845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19567974063736461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187977936182507134081 : Int) * 32 - (20 : Int) * 78271896254945845000) * (19567974063736461250 : Int) = (34764500255791495239 : Int) * 78271896254945845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G016082X - pinnedEdge 3) = N3.frac (34764500255791495239) (19567974063736461250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G016082P03U = N3.frac (34764500255791495239) (19567974063736461250) := rfl
  have hInt9 : (19567974063736461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19567974063736461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34764500255791495239 : Int) * 19567974063736461250 = (34764500255791495239 : Int) * 19567974063736461250 := rfl
  have hBridge12 : (q11EdgeS001G016082X - pinnedEdge 3) = q11EdgeS001G016082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G016082P03LogArgument_exact : q11EdgeS001G016082P03U ^ 2 + q11EdgeS001G016082Y ^ 2 = q11EdgeS001G016082P03LogArgument := by
  have hBridge1 : q11EdgeS001G016082P03U = N3.frac (34764500255791495239) (19567974063736461250) := rfl
  have hInt2 : (19567974063736461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19567974063736461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (382905608959062837246351492672751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34764500255791495239 : Int) * (34764500255791495239 : Int) * (382905608959062837246351492672751562500 : Int) = (1208570478034926937901720036603359667121 : Int) * 19567974063736461250 * 19567974063736461250 := rfl
  have hBridge6 : (q11EdgeS001G016082P03U * q11EdgeS001G016082P03U) = N3.frac (1208570478034926937901720036603359667121) (382905608959062837246351492672751562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03U ^ 2) = (q11EdgeS001G016082P03U * q11EdgeS001G016082P03U) := pow_two q11EdgeS001G016082P03U
  have hBridge8 : (q11EdgeS001G016082P03U ^ 2) = N3.frac (1208570478034926937901720036603359667121) (382905608959062837246351492672751562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt10 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245059589733800215837664955310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1551550283750000 : Int) * (1551550283750000 : Int) * (245059589733800215837664955310561 : Int) = (2407308283004705514062500000000 : Int) * 15654379250989169 * 15654379250989169 := rfl
  have hBridge14 : (q11EdgeS001G016082Y * q11EdgeS001G016082Y) = N3.frac (2407308283004705514062500000000) (245059589733800215837664955310561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G016082Y ^ 2) = (q11EdgeS001G016082Y * q11EdgeS001G016082Y) := pow_two q11EdgeS001G016082Y
  have hBridge16 : (q11EdgeS001G016082Y ^ 2) = N3.frac (2407308283004705514062500000000) (245059589733800215837664955310561) := hBridge15.trans hBridge14
  have hInt17 : (382905608959062837246351492672751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245059589733800215837664955310561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (382905608959062837246351492672751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1208570478034926937901720036603359667121 : Int) * 245059589733800215837664955310561 + (2407308283004705514062500000000 : Int) * 382905608959062837246351492672751562500) * (382905608959062837246351492672751562500 : Int) = (1212331897227121790267442692853359667121 : Int) * 382905608959062837246351492672751562500 * 245059589733800215837664955310561 := rfl
  have hBridge21 : ((q11EdgeS001G016082P03U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = N3.frac (1212331897227121790267442692853359667121) (382905608959062837246351492672751562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G016082P03LogArgument = N3.frac (1212331897227121790267442692853359667121) (382905608959062837246351492672751562500) := rfl
  have hInt23 : (382905608959062837246351492672751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (382905608959062837246351492672751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1212331897227121790267442692853359667121 : Int) * 382905608959062837246351492672751562500 = (1212331897227121790267442692853359667121 : Int) * 382905608959062837246351492672751562500 := rfl
  have hBridge26 : ((q11EdgeS001G016082P03U ^ 2) + (q11EdgeS001G016082Y ^ 2)) = q11EdgeS001G016082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G016082P03AtanArgument_exact : q11EdgeS001G016082P03U / q11EdgeS001G016082Y = q11EdgeS001G016082P03AtanArgument := by
  have hBridge1 : q11EdgeS001G016082P03U = N3.frac (34764500255791495239) (19567974063736461250) := rfl
  have hBridge2 : q11EdgeS001G016082Y = N3.frac (1551550283750000) (15654379250989169) := rfl
  have hInt3 : (19567974063736461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1939437854687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1551550283750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34764500255791495239 : Int) * 15654379250989169 * (1939437854687500000 : Int) = (34764500255791495239 : Int) * 19567974063736461250 * (1551550283750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G016082P03U / q11EdgeS001G016082Y) = N3.frac (34764500255791495239) (1939437854687500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G016082P03AtanArgument = N3.frac (34764500255791495239) (1939437854687500000) := rfl
  have hInt10 : (1939437854687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1939437854687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34764500255791495239 : Int) * 1939437854687500000 = (34764500255791495239 : Int) * 1939437854687500000 := rfl
  have hBridge13 : (q11EdgeS001G016082P03U / q11EdgeS001G016082Y) = q11EdgeS001G016082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G016082P03LogK : Int := 2
def q11EdgeS001G016082P03LogDown : Rat := ((870301313519 : Rat) / 1099511627776)
def q11EdgeS001G016082P03LogUp : Rat := ((54393832095 : Rat) / 68719476736)
def q11EdgeS001G016082P03LogY : Rat := ((-229210314257 : Rat) / 1969812941295)
theorem q11EdgeS001G016082P03LogK_exact : logRed q11EdgeS001G016082P03LogArgument = q11EdgeS001G016082P03LogK := by
  have hBridge1 : q11EdgeS001G016082P03LogArgument = N3.frac (1212331897227121790267442692853359667121) (382905608959062837246351492672751562500) := rfl
  have hInt2 : (382905608959062837246351492672751562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5915039334884902352053313964558915719 : Int) * 1212331897227121790267442692853359667121 + (18727829238460516941456853513212849942 : Int) * 382905608959062837246351492672751562500 = 1 := rfl
  have hBridge4 : q11EdgeS001G016082P03LogArgument.num = (1212331897227121790267442692853359667121 : Int) ∧ q11EdgeS001G016082P03LogArgument.den = (382905608959062837246351492672751562500 : Nat) := N3.canonical hInt2 (-5915039334884902352053313964558915719) (18727829238460516941456853513212849942) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1212331897227121790267442692853359667121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1212331897227121790267442692853359667121 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1212331897227121790267442692853359667121 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 382905608959062837246351492672751562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (382905608959062837246351492672751562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 382905608959062837246351492672751562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (382905608959062837246351492672751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (765811217918125674492702985345503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1212331897227121790267442692853359667121 : Int) * 1 * (765811217918125674492702985345503125000 : Int) = (1212331897227121790267442692853359667121 : Int) * 382905608959062837246351492672751562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G016082P03LogArgument / pow2z (1 : Int)) = N3.frac (1212331897227121790267442692853359667121) (765811217918125674492702985345503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (765811217918125674492702985345503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 765811217918125674492702985345503124999 rfl
  have hInt41 : (4 : Int) * 765811217918125674492702985345503125000 < (1212331897227121790267442692853359667121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 573750820008862672831516137178066501362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G016082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G016082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G016082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1212331897227121790267442692853359667121 : Int) - (Nat.log2 382905608959062837246351492672751562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G016082P03LogArgument (1) he hBridge42
theorem q11EdgeS001G016082P03LogDown_exact : rdn (q11EdgeS001G016082P03LogArgument / pow2z q11EdgeS001G016082P03LogK) = q11EdgeS001G016082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G016082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P03LogArgument = N3.frac (1212331897227121790267442692853359667121) (382905608959062837246351492672751562500) := rfl
  have hInt10 : (382905608959062837246351492672751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1212331897227121790267442692853359667121 : Int) * 1 * (1531622435836251348985405970691006250000 : Int) = (1212331897227121790267442692853359667121 : Int) * 382905608959062837246351492672751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P03LogArgument / pow2z q11EdgeS001G016082P03LogK) = N3.frac (1212331897227121790267442692853359667121) (1531622435836251348985405970691006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1531622435836251348985405970691006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (870301313519 : Int) * 1531622435836251348985405970691006250000 ≤ (1212331897227121790267442692853359667121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1499174173320705342146334211757723802896 rfl
  have hInt18 : (1212331897227121790267442692853359667121 : Int) * 1099511627776 < ((870301313519 : Int)+1) * 1531622435836251348985405970691006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32448262515546006839071758933282447103 rfl
  have hBridge19 : (rdn (q11EdgeS001G016082P03LogArgument / pow2z q11EdgeS001G016082P03LogK)) = N3.frac (870301313519) 1099511627776 := root129_rdn_cert (870301313519 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P03LogDown = N3.frac (870301313519) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870301313519 : Int) * 1099511627776 = (870301313519 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G016082P03LogArgument / pow2z q11EdgeS001G016082P03LogK)) = q11EdgeS001G016082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P03LogUp_exact : rup (q11EdgeS001G016082P03LogArgument / pow2z q11EdgeS001G016082P03LogK) = q11EdgeS001G016082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G016082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G016082P03LogK]
  have hBridge8 : pow2z q11EdgeS001G016082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P03LogArgument = N3.frac (1212331897227121790267442692853359667121) (382905608959062837246351492672751562500) := rfl
  have hInt10 : (382905608959062837246351492672751562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1531622435836251348985405970691006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1212331897227121790267442692853359667121 : Int) * 1 * (1531622435836251348985405970691006250000 : Int) = (1212331897227121790267442692853359667121 : Int) * 382905608959062837246351492672751562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P03LogArgument / pow2z q11EdgeS001G016082P03LogK) = N3.frac (1212331897227121790267442692853359667121) (1531622435836251348985405970691006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1531622435836251348985405970691006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((870301313520 : Int)-1) * 1531622435836251348985405970691006250000 < (1212331897227121790267442692853359667121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1499174173320705342146334211757723802895 rfl
  have hInt18 : (1212331897227121790267442692853359667121 : Int) * 1099511627776 ≤ (870301313520 : Int) * 1531622435836251348985405970691006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32448262515546006839071758933282447104 rfl
  have hBridge19 : (rup (q11EdgeS001G016082P03LogArgument / pow2z q11EdgeS001G016082P03LogK)) = N3.frac (870301313520) 1099511627776 := root129_rup_cert (870301313520 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G016082P03LogUp = N3.frac (54393832095) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (870301313520 : Int) * 68719476736 = (54393832095 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G016082P03LogArgument / pow2z q11EdgeS001G016082P03LogK)) = q11EdgeS001G016082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G016082P03LogY_exact : logCoordinate q11EdgeS001G016082P03LogDown = q11EdgeS001G016082P03LogY := by
  have hBridge1 : q11EdgeS001G016082P03LogDown = N3.frac (870301313519) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((870301313519 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-229210314257 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G016082P03LogDown - (1 : Rat)) = N3.frac (-229210314257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((870301313519 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1969812941295 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G016082P03LogDown + (1 : Rat)) = N3.frac (1969812941295) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-229210314257 : Int) * 1099511627776 * (1969812941295 : Int) = (-229210314257 : Int) * 1099511627776 * (1969812941295 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G016082P03LogDown - (1 : Rat)) / (q11EdgeS001G016082P03LogDown + (1 : Rat))) = N3.frac (-229210314257) (1969812941295) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G016082P03LogDown = ((q11EdgeS001G016082P03LogDown - (1 : Rat)) / (q11EdgeS001G016082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G016082P03LogDown = N3.frac (-229210314257) (1969812941295) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hInt23 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-229210314257 : Int) * 1969812941295 = (-229210314257 : Int) * 1969812941295 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G016082P03LogDown = q11EdgeS001G016082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G016082P03LogH0 : Rat := ((22677284328870500816647537093384770066815786525415685115729710329619403009832527340242596077018118986768072316753583052146356 : Rat) / 22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375)
def q11EdgeS001G016082P03LogH1 : Rat := ((1955222853143156151788262248846138530650432446222443127620534316515344041919382961461205840524614469 : Rat) / 5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375)
def q11EdgeS001G016082P03LogH2 : Rat := ((302812459468567097702246371920474781444013740811261942858726745632500183456 : Rat) / 1499406497846200704765147566347666159407796362823630140958751913154489359375)
def q11EdgeS001G016082P03LogH3 : Rat := ((55791905873553349710741636522161495392037858159869 : Rat) / 386428737321201326191238461770655026178611266499375)
def q11EdgeS001G016082P03LogH4 : Rat := ((1598319613854888316896508 : Rat) / 14227264420208616759682425)
def q11EdgeS001G016082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P03LogP1 : Rat := ((52537368161792697462049 : Rat) / 3880163023693259116277025)
def q11EdgeS001G016082P03LogP2 : Rat := ((2760175053367748998729545646110116925795278401 : Rat) / 15055665090436415306152147861194351669296542850625)
def q11EdgeS001G016082P03LogP3 : Rat := ((145012332969777235829708838639502802236286446665088945810420086903649 : Rat) / 58418434981020806679161593494064915301602455694427148349042282330694390625)
def q11EdgeS001G016082P03LogP4 : Rat := ((7618566325233656033253280498902405824223112299266196439739411022961386941706541585097116801 : Rat) / 226673051315385753479343567884047805212046276097809133170863512642693225283235910548506801062890625)
def q11EdgeS001G016082P03LogP5 : Rat := ((400259423893836669557531151576314763396123744298797269623493118697462920928437967171119561737203135010340017785249 : Rat) / 879528392181684470870263573113301029837284758515689466998793551570825954724607475704938805048646628762906886656634775390625)
def q11EdgeS001G016082P03LogP6 : Rat := ((21028576713337541916827954277762729815810560873224214159861043460612396010441272181994795244862889091160640150801177377527997404209515201 : Rat) / 3412713545631755457628544587168665461368815232842660508518831686665866100314926071805819871989346103898721306918280687253548606057592490840087890625)
theorem q11EdgeS001G016082P03LogH6_exact : hsum (q11EdgeS001G016082P03LogY ^ 2) 6 0 = q11EdgeS001G016082P03LogH6 := by
  have hBridge1 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hInt2 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229210314257 : Int) * (-229210314257 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1969812941295 * 1969812941295 := rfl
  have hBridge6 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03LogY ^ 2) = (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) := pow_two q11EdgeS001G016082P03LogY
  have hBridge8 : (q11EdgeS001G016082P03LogY ^ 2) = N3.frac (52537368161792697462049) (3880163023693259116277025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G016082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G016082P03LogH5_exact : hsum (q11EdgeS001G016082P03LogY ^ 2) 5 1 = q11EdgeS001G016082P03LogH5 := by
  have hBridge1 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hInt2 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229210314257 : Int) * (-229210314257 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1969812941295 * 1969812941295 := rfl
  have hBridge6 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03LogY ^ 2) = (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) := pow_two q11EdgeS001G016082P03LogY
  have hBridge8 : (q11EdgeS001G016082P03LogY ^ 2) = N3.frac (52537368161792697462049) (3880163023693259116277025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52537368161792697462049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3880163023693259116277025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH6)) = q11EdgeS001G016082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P03LogY ^ 2) 5 0 q11EdgeS001G016082P03LogH6 q11EdgeS001G016082P03LogH5 q11EdgeS001G016082P03LogH6_exact hBridge32
theorem q11EdgeS001G016082P03LogH4_exact : hsum (q11EdgeS001G016082P03LogY ^ 2) 4 2 = q11EdgeS001G016082P03LogH4 := by
  have hBridge1 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hInt2 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229210314257 : Int) * (-229210314257 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1969812941295 * 1969812941295 := rfl
  have hBridge6 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03LogY ^ 2) = (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) := pow_two q11EdgeS001G016082P03LogY
  have hBridge8 : (q11EdgeS001G016082P03LogY ^ 2) = N3.frac (52537368161792697462049) (3880163023693259116277025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P03LogH4 = N3.frac (1598319613854888316896508) (14227264420208616759682425) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42681793260625850279047275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52537368161792697462049 : Int) * (1 : Int) * (42681793260625850279047275 : Int) = (52537368161792697462049 : Int) * 3880163023693259116277025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH5) = N3.frac (52537368161792697462049) (42681793260625850279047275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42681793260625850279047275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14227264420208616759682425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42681793260625850279047275 + (52537368161792697462049 : Int) * 9) * (14227264420208616759682425 : Int) = (1598319613854888316896508 : Int) * 9 * 42681793260625850279047275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH5)) = N3.frac (1598319613854888316896508) (14227264420208616759682425) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14227264420208616759682425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14227264420208616759682425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1598319613854888316896508 : Int) * 14227264420208616759682425 = (1598319613854888316896508 : Int) * 14227264420208616759682425 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH5)) = q11EdgeS001G016082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P03LogY ^ 2) 4 1 q11EdgeS001G016082P03LogH5 q11EdgeS001G016082P03LogH4 q11EdgeS001G016082P03LogH5_exact hBridge32
theorem q11EdgeS001G016082P03LogH3_exact : hsum (q11EdgeS001G016082P03LogY ^ 2) 3 3 = q11EdgeS001G016082P03LogH3 := by
  have hBridge1 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hInt2 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229210314257 : Int) * (-229210314257 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1969812941295 * 1969812941295 := rfl
  have hBridge6 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03LogY ^ 2) = (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) := pow_two q11EdgeS001G016082P03LogY
  have hBridge8 : (q11EdgeS001G016082P03LogY ^ 2) = N3.frac (52537368161792697462049) (3880163023693259116277025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P03LogH3 = N3.frac (55791905873553349710741636522161495392037858159869) (386428737321201326191238461770655026178611266499375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P03LogH4 = N3.frac (1598319613854888316896508) (14227264420208616759682425) := rfl
  have hInt19 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14227264420208616759682425 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (55204105331600189455891208824379289454087323785625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52537368161792697462049 : Int) * (1598319613854888316896508 : Int) * (55204105331600189455891208824379289454087323785625 : Int) = (83971505993308607835775385397457991135790624892 : Int) * 3880163023693259116277025 * 14227264420208616759682425 := rfl
  have hBridge23 : ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH4) = N3.frac (83971505993308607835775385397457991135790624892) (55204105331600189455891208824379289454087323785625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55204105331600189455891208824379289454087323785625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (386428737321201326191238461770655026178611266499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 55204105331600189455891208824379289454087323785625 + (83971505993308607835775385397457991135790624892 : Int) * 7) * (386428737321201326191238461770655026178611266499375 : Int) = (55791905873553349710741636522161495392037858159869 : Int) * 7 * 55204105331600189455891208824379289454087323785625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH4)) = N3.frac (55791905873553349710741636522161495392037858159869) (386428737321201326191238461770655026178611266499375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (386428737321201326191238461770655026178611266499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (386428737321201326191238461770655026178611266499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55791905873553349710741636522161495392037858159869 : Int) * 386428737321201326191238461770655026178611266499375 = (55791905873553349710741636522161495392037858159869 : Int) * 386428737321201326191238461770655026178611266499375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH4)) = q11EdgeS001G016082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P03LogY ^ 2) 3 2 q11EdgeS001G016082P03LogH4 q11EdgeS001G016082P03LogH3 q11EdgeS001G016082P03LogH4_exact hBridge32
theorem q11EdgeS001G016082P03LogH2_exact : hsum (q11EdgeS001G016082P03LogY ^ 2) 2 4 = q11EdgeS001G016082P03LogH2 := by
  have hBridge1 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hInt2 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229210314257 : Int) * (-229210314257 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1969812941295 * 1969812941295 := rfl
  have hBridge6 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03LogY ^ 2) = (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) := pow_two q11EdgeS001G016082P03LogY
  have hBridge8 : (q11EdgeS001G016082P03LogY ^ 2) = N3.frac (52537368161792697462049) (3880163023693259116277025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P03LogH2 = N3.frac (302812459468567097702246371920474781444013740811261942858726745632500183456) (1499406497846200704765147566347666159407796362823630140958751913154489359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P03LogH3 = N3.frac (55791905873553349710741636522161495392037858159869) (386428737321201326191238461770655026178611266499375) := rfl
  have hInt19 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (386428737321201326191238461770655026178611266499375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1499406497846200704765147566347666159407796362823630140958751913154489359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52537368161792697462049 : Int) * (55791905873553349710741636522161495392037858159869 : Int) * (1499406497846200704765147566347666159407796362823630140958751913154489359375 : Int) = (2931159899326956749216858650941549562454468246535914666976363001602311581 : Int) * 3880163023693259116277025 * 386428737321201326191238461770655026178611266499375 := rfl
  have hBridge23 : ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH3) = N3.frac (2931159899326956749216858650941549562454468246535914666976363001602311581) (1499406497846200704765147566347666159407796362823630140958751913154489359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1499406497846200704765147566347666159407796362823630140958751913154489359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1499406497846200704765147566347666159407796362823630140958751913154489359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1499406497846200704765147566347666159407796362823630140958751913154489359375 + (2931159899326956749216858650941549562454468246535914666976363001602311581 : Int) * 5) * (1499406497846200704765147566347666159407796362823630140958751913154489359375 : Int) = (302812459468567097702246371920474781444013740811261942858726745632500183456 : Int) * 5 * 1499406497846200704765147566347666159407796362823630140958751913154489359375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH3)) = N3.frac (302812459468567097702246371920474781444013740811261942858726745632500183456) (1499406497846200704765147566347666159407796362823630140958751913154489359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1499406497846200704765147566347666159407796362823630140958751913154489359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1499406497846200704765147566347666159407796362823630140958751913154489359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (302812459468567097702246371920474781444013740811261942858726745632500183456 : Int) * 1499406497846200704765147566347666159407796362823630140958751913154489359375 = (302812459468567097702246371920474781444013740811261942858726745632500183456 : Int) * 1499406497846200704765147566347666159407796362823630140958751913154489359375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH3)) = q11EdgeS001G016082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P03LogY ^ 2) 2 3 q11EdgeS001G016082P03LogH3 q11EdgeS001G016082P03LogH2 q11EdgeS001G016082P03LogH3_exact hBridge32
theorem q11EdgeS001G016082P03LogH1_exact : hsum (q11EdgeS001G016082P03LogY ^ 2) 1 5 = q11EdgeS001G016082P03LogH1 := by
  have hBridge1 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hInt2 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229210314257 : Int) * (-229210314257 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1969812941295 * 1969812941295 := rfl
  have hBridge6 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03LogY ^ 2) = (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) := pow_two q11EdgeS001G016082P03LogY
  have hBridge8 : (q11EdgeS001G016082P03LogY ^ 2) = N3.frac (52537368161792697462049) (3880163023693259116277025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P03LogH1 = N3.frac (1955222853143156151788262248846138530650432446222443127620534316515344041919382961461205840524614469) (5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P03LogH2 = N3.frac (302812459468567097702246371920474781444013740811261942858726745632500183456) (1499406497846200704765147566347666159407796362823630140958751913154489359375) := rfl
  have hInt19 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1499406497846200704765147566347666159407796362823630140958751913154489359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52537368161792697462049 : Int) * (302812459468567097702246371920474781444013740811261942858726745632500183456 : Int) * (5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375 : Int) = (15908969667078038687211723615951752725147639607853877158702041683413114496142393435092098097661344 : Int) * 3880163023693259116277025 * 1499406497846200704765147566347666159407796362823630140958751913154489359375 := rfl
  have hBridge23 : ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH2) = N3.frac (15908969667078038687211723615951752725147639607853877158702041683413114496142393435092098097661344) (5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375 + (15908969667078038687211723615951752725147639607853877158702041683413114496142393435092098097661344 : Int) * 3) * (5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375 : Int) = (1955222853143156151788262248846138530650432446222443127620534316515344041919382961461205840524614469 : Int) * 3 * 5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH2)) = N3.frac (1955222853143156151788262248846138530650432446222443127620534316515344041919382961461205840524614469) (5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1955222853143156151788262248846138530650432446222443127620534316515344041919382961461205840524614469 : Int) * 5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375 = (1955222853143156151788262248846138530650432446222443127620534316515344041919382961461205840524614469 : Int) * 5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH2)) = q11EdgeS001G016082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P03LogY ^ 2) 1 4 q11EdgeS001G016082P03LogH2 q11EdgeS001G016082P03LogH1 q11EdgeS001G016082P03LogH2_exact hBridge32
theorem q11EdgeS001G016082P03LogH0_exact : hsum (q11EdgeS001G016082P03LogY ^ 2) 0 6 = q11EdgeS001G016082P03LogH0 := by
  have hBridge1 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hInt2 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-229210314257 : Int) * (-229210314257 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1969812941295 * 1969812941295 := rfl
  have hBridge6 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03LogY ^ 2) = (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) := pow_two q11EdgeS001G016082P03LogY
  have hBridge8 : (q11EdgeS001G016082P03LogY ^ 2) = N3.frac (52537368161792697462049) (3880163023693259116277025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G016082P03LogH0 = N3.frac (22677284328870500816647537093384770066815786525415685115729710329619403009832527340242596077018118986768072316753583052146356) (22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G016082P03LogH1 = N3.frac (1955222853143156151788262248846138530650432446222443127620534316515344041919382961461205840524614469) (5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375) := rfl
  have hInt19 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (52537368161792697462049 : Int) * (1955222853143156151788262248846138530650432446222443127620534316515344041919382961461205840524614469 : Int) * (22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375 : Int) = (102722262873932730977438716810043634325477723512988796094009172634870171900935463815833414102855515186795559233290483786981 : Int) * 3880163023693259116277025 * 5817941650428234339303151575690560333775854419843767751385496824495792782269721704078341227280859375 := rfl
  have hBridge23 : ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH1) = N3.frac (102722262873932730977438716810043634325477723512988796094009172634870171900935463815833414102855515186795559233290483786981) (22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375 + (102722262873932730977438716810043634325477723512988796094009172634870171900935463815833414102855515186795559233290483786981 : Int) * 1) * (22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375 : Int) = (22677284328870500816647537093384770066815786525415685115729710329619403009832527340242596077018118986768072316753583052146356 : Int) * 1 * 22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH1)) = N3.frac (22677284328870500816647537093384770066815786525415685115729710329619403009832527340242596077018118986768072316753583052146356) (22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22677284328870500816647537093384770066815786525415685115729710329619403009832527340242596077018118986768072316753583052146356 : Int) * 22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375 = (22677284328870500816647537093384770066815786525415685115729710329619403009832527340242596077018118986768072316753583052146356 : Int) * 22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G016082P03LogY ^ 2) * q11EdgeS001G016082P03LogH1)) = q11EdgeS001G016082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G016082P03LogY ^ 2) 0 5 q11EdgeS001G016082P03LogH1 q11EdgeS001G016082P03LogH0 q11EdgeS001G016082P03LogH1_exact hBridge32
theorem q11EdgeS001G016082P03LogP0_exact : (q11EdgeS001G016082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P03LogP0 := by
  have hBridge1 : q11EdgeS001G016082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G016082P03LogP1_exact : (q11EdgeS001G016082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P03LogP1 := by
  have hBridge1 : q11EdgeS001G016082P03LogP1 = N3.frac (52537368161792697462049) (3880163023693259116277025) := rfl
  have hBridge2 : q11EdgeS001G016082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hInt4 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229210314257 : Int) * (-229210314257 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1969812941295 * 1969812941295 := rfl
  have hBridge8 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P03LogY ^ 2) = (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) := pow_two q11EdgeS001G016082P03LogY
  have hBridge10 : (q11EdgeS001G016082P03LogY ^ 2) = N3.frac (52537368161792697462049) (3880163023693259116277025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (52537368161792697462049 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1 * 3880163023693259116277025 := rfl
  have hBridge15 : (q11EdgeS001G016082P03LogP0 * (q11EdgeS001G016082P03LogY ^ 2)) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52537368161792697462049 : Int) * 3880163023693259116277025 = (52537368161792697462049 : Int) * 3880163023693259116277025 := rfl
  have hBridge19 : (q11EdgeS001G016082P03LogP0 * (q11EdgeS001G016082P03LogY ^ 2)) = q11EdgeS001G016082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P03LogY ^ 2) 0 q11EdgeS001G016082P03LogP0 q11EdgeS001G016082P03LogP1 q11EdgeS001G016082P03LogP0_exact hBridge19
theorem q11EdgeS001G016082P03LogP2_exact : (q11EdgeS001G016082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P03LogP2 := by
  have hBridge1 : q11EdgeS001G016082P03LogP2 = N3.frac (2760175053367748998729545646110116925795278401) (15055665090436415306152147861194351669296542850625) := rfl
  have hBridge2 : q11EdgeS001G016082P03LogP1 = N3.frac (52537368161792697462049) (3880163023693259116277025) := rfl
  have hBridge3 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hInt4 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229210314257 : Int) * (-229210314257 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1969812941295 * 1969812941295 := rfl
  have hBridge8 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P03LogY ^ 2) = (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) := pow_two q11EdgeS001G016082P03LogY
  have hBridge10 : (q11EdgeS001G016082P03LogY ^ 2) = N3.frac (52537368161792697462049) (3880163023693259116277025) := hBridge9.trans hBridge8
  have hInt11 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15055665090436415306152147861194351669296542850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (52537368161792697462049 : Int) * (52537368161792697462049 : Int) * (15055665090436415306152147861194351669296542850625 : Int) = (2760175053367748998729545646110116925795278401 : Int) * 3880163023693259116277025 * 3880163023693259116277025 := rfl
  have hBridge15 : (q11EdgeS001G016082P03LogP1 * (q11EdgeS001G016082P03LogY ^ 2)) = N3.frac (2760175053367748998729545646110116925795278401) (15055665090436415306152147861194351669296542850625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15055665090436415306152147861194351669296542850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15055665090436415306152147861194351669296542850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2760175053367748998729545646110116925795278401 : Int) * 15055665090436415306152147861194351669296542850625 = (2760175053367748998729545646110116925795278401 : Int) * 15055665090436415306152147861194351669296542850625 := rfl
  have hBridge19 : (q11EdgeS001G016082P03LogP1 * (q11EdgeS001G016082P03LogY ^ 2)) = q11EdgeS001G016082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P03LogY ^ 2) 1 q11EdgeS001G016082P03LogP1 q11EdgeS001G016082P03LogP2 q11EdgeS001G016082P03LogP1_exact hBridge19
theorem q11EdgeS001G016082P03LogP3_exact : (q11EdgeS001G016082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P03LogP3 := by
  have hBridge1 : q11EdgeS001G016082P03LogP3 = N3.frac (145012332969777235829708838639502802236286446665088945810420086903649) (58418434981020806679161593494064915301602455694427148349042282330694390625) := rfl
  have hBridge2 : q11EdgeS001G016082P03LogP2 = N3.frac (2760175053367748998729545646110116925795278401) (15055665090436415306152147861194351669296542850625) := rfl
  have hBridge3 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hInt4 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229210314257 : Int) * (-229210314257 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1969812941295 * 1969812941295 := rfl
  have hBridge8 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P03LogY ^ 2) = (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) := pow_two q11EdgeS001G016082P03LogY
  have hBridge10 : (q11EdgeS001G016082P03LogY ^ 2) = N3.frac (52537368161792697462049) (3880163023693259116277025) := hBridge9.trans hBridge8
  have hInt11 : (15055665090436415306152147861194351669296542850625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58418434981020806679161593494064915301602455694427148349042282330694390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2760175053367748998729545646110116925795278401 : Int) * (52537368161792697462049 : Int) * (58418434981020806679161593494064915301602455694427148349042282330694390625 : Int) = (145012332969777235829708838639502802236286446665088945810420086903649 : Int) * 15055665090436415306152147861194351669296542850625 * 3880163023693259116277025 := rfl
  have hBridge15 : (q11EdgeS001G016082P03LogP2 * (q11EdgeS001G016082P03LogY ^ 2)) = N3.frac (145012332969777235829708838639502802236286446665088945810420086903649) (58418434981020806679161593494064915301602455694427148349042282330694390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58418434981020806679161593494064915301602455694427148349042282330694390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58418434981020806679161593494064915301602455694427148349042282330694390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (145012332969777235829708838639502802236286446665088945810420086903649 : Int) * 58418434981020806679161593494064915301602455694427148349042282330694390625 = (145012332969777235829708838639502802236286446665088945810420086903649 : Int) * 58418434981020806679161593494064915301602455694427148349042282330694390625 := rfl
  have hBridge19 : (q11EdgeS001G016082P03LogP2 * (q11EdgeS001G016082P03LogY ^ 2)) = q11EdgeS001G016082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P03LogY ^ 2) 2 q11EdgeS001G016082P03LogP2 q11EdgeS001G016082P03LogP3 q11EdgeS001G016082P03LogP2_exact hBridge19
theorem q11EdgeS001G016082P03LogP4_exact : (q11EdgeS001G016082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P03LogP4 := by
  have hBridge1 : q11EdgeS001G016082P03LogP4 = N3.frac (7618566325233656033253280498902405824223112299266196439739411022961386941706541585097116801) (226673051315385753479343567884047805212046276097809133170863512642693225283235910548506801062890625) := rfl
  have hBridge2 : q11EdgeS001G016082P03LogP3 = N3.frac (145012332969777235829708838639502802236286446665088945810420086903649) (58418434981020806679161593494064915301602455694427148349042282330694390625) := rfl
  have hBridge3 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hInt4 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229210314257 : Int) * (-229210314257 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1969812941295 * 1969812941295 := rfl
  have hBridge8 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P03LogY ^ 2) = (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) := pow_two q11EdgeS001G016082P03LogY
  have hBridge10 : (q11EdgeS001G016082P03LogY ^ 2) = N3.frac (52537368161792697462049) (3880163023693259116277025) := hBridge9.trans hBridge8
  have hInt11 : (58418434981020806679161593494064915301602455694427148349042282330694390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (226673051315385753479343567884047805212046276097809133170863512642693225283235910548506801062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145012332969777235829708838639502802236286446665088945810420086903649 : Int) * (52537368161792697462049 : Int) * (226673051315385753479343567884047805212046276097809133170863512642693225283235910548506801062890625 : Int) = (7618566325233656033253280498902405824223112299266196439739411022961386941706541585097116801 : Int) * 58418434981020806679161593494064915301602455694427148349042282330694390625 * 3880163023693259116277025 := rfl
  have hBridge15 : (q11EdgeS001G016082P03LogP3 * (q11EdgeS001G016082P03LogY ^ 2)) = N3.frac (7618566325233656033253280498902405824223112299266196439739411022961386941706541585097116801) (226673051315385753479343567884047805212046276097809133170863512642693225283235910548506801062890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (226673051315385753479343567884047805212046276097809133170863512642693225283235910548506801062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (226673051315385753479343567884047805212046276097809133170863512642693225283235910548506801062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7618566325233656033253280498902405824223112299266196439739411022961386941706541585097116801 : Int) * 226673051315385753479343567884047805212046276097809133170863512642693225283235910548506801062890625 = (7618566325233656033253280498902405824223112299266196439739411022961386941706541585097116801 : Int) * 226673051315385753479343567884047805212046276097809133170863512642693225283235910548506801062890625 := rfl
  have hBridge19 : (q11EdgeS001G016082P03LogP3 * (q11EdgeS001G016082P03LogY ^ 2)) = q11EdgeS001G016082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P03LogY ^ 2) 3 q11EdgeS001G016082P03LogP3 q11EdgeS001G016082P03LogP4 q11EdgeS001G016082P03LogP3_exact hBridge19
theorem q11EdgeS001G016082P03LogP5_exact : (q11EdgeS001G016082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P03LogP5 := by
  have hBridge1 : q11EdgeS001G016082P03LogP5 = N3.frac (400259423893836669557531151576314763396123744298797269623493118697462920928437967171119561737203135010340017785249) (879528392181684470870263573113301029837284758515689466998793551570825954724607475704938805048646628762906886656634775390625) := rfl
  have hBridge2 : q11EdgeS001G016082P03LogP4 = N3.frac (7618566325233656033253280498902405824223112299266196439739411022961386941706541585097116801) (226673051315385753479343567884047805212046276097809133170863512642693225283235910548506801062890625) := rfl
  have hBridge3 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hInt4 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229210314257 : Int) * (-229210314257 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1969812941295 * 1969812941295 := rfl
  have hBridge8 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P03LogY ^ 2) = (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) := pow_two q11EdgeS001G016082P03LogY
  have hBridge10 : (q11EdgeS001G016082P03LogY ^ 2) = N3.frac (52537368161792697462049) (3880163023693259116277025) := hBridge9.trans hBridge8
  have hInt11 : (226673051315385753479343567884047805212046276097809133170863512642693225283235910548506801062890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (879528392181684470870263573113301029837284758515689466998793551570825954724607475704938805048646628762906886656634775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7618566325233656033253280498902405824223112299266196439739411022961386941706541585097116801 : Int) * (52537368161792697462049 : Int) * (879528392181684470870263573113301029837284758515689466998793551570825954724607475704938805048646628762906886656634775390625 : Int) = (400259423893836669557531151576314763396123744298797269623493118697462920928437967171119561737203135010340017785249 : Int) * 226673051315385753479343567884047805212046276097809133170863512642693225283235910548506801062890625 * 3880163023693259116277025 := rfl
  have hBridge15 : (q11EdgeS001G016082P03LogP4 * (q11EdgeS001G016082P03LogY ^ 2)) = N3.frac (400259423893836669557531151576314763396123744298797269623493118697462920928437967171119561737203135010340017785249) (879528392181684470870263573113301029837284758515689466998793551570825954724607475704938805048646628762906886656634775390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (879528392181684470870263573113301029837284758515689466998793551570825954724607475704938805048646628762906886656634775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (879528392181684470870263573113301029837284758515689466998793551570825954724607475704938805048646628762906886656634775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (400259423893836669557531151576314763396123744298797269623493118697462920928437967171119561737203135010340017785249 : Int) * 879528392181684470870263573113301029837284758515689466998793551570825954724607475704938805048646628762906886656634775390625 = (400259423893836669557531151576314763396123744298797269623493118697462920928437967171119561737203135010340017785249 : Int) * 879528392181684470870263573113301029837284758515689466998793551570825954724607475704938805048646628762906886656634775390625 := rfl
  have hBridge19 : (q11EdgeS001G016082P03LogP4 * (q11EdgeS001G016082P03LogY ^ 2)) = q11EdgeS001G016082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P03LogY ^ 2) 4 q11EdgeS001G016082P03LogP4 q11EdgeS001G016082P03LogP5 q11EdgeS001G016082P03LogP4_exact hBridge19
theorem q11EdgeS001G016082P03LogP6_exact : (q11EdgeS001G016082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P03LogP6 := by
  have hBridge1 : q11EdgeS001G016082P03LogP6 = N3.frac (21028576713337541916827954277762729815810560873224214159861043460612396010441272181994795244862889091160640150801177377527997404209515201) (3412713545631755457628544587168665461368815232842660508518831686665866100314926071805819871989346103898721306918280687253548606057592490840087890625) := rfl
  have hBridge2 : q11EdgeS001G016082P03LogP5 = N3.frac (400259423893836669557531151576314763396123744298797269623493118697462920928437967171119561737203135010340017785249) (879528392181684470870263573113301029837284758515689466998793551570825954724607475704938805048646628762906886656634775390625) := rfl
  have hBridge3 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hInt4 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-229210314257 : Int) * (-229210314257 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1969812941295 * 1969812941295 := rfl
  have hBridge8 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P03LogY ^ 2) = (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) := pow_two q11EdgeS001G016082P03LogY
  have hBridge10 : (q11EdgeS001G016082P03LogY ^ 2) = N3.frac (52537368161792697462049) (3880163023693259116277025) := hBridge9.trans hBridge8
  have hInt11 : (879528392181684470870263573113301029837284758515689466998793551570825954724607475704938805048646628762906886656634775390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3412713545631755457628544587168665461368815232842660508518831686665866100314926071805819871989346103898721306918280687253548606057592490840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (400259423893836669557531151576314763396123744298797269623493118697462920928437967171119561737203135010340017785249 : Int) * (52537368161792697462049 : Int) * (3412713545631755457628544587168665461368815232842660508518831686665866100314926071805819871989346103898721306918280687253548606057592490840087890625 : Int) = (21028576713337541916827954277762729815810560873224214159861043460612396010441272181994795244862889091160640150801177377527997404209515201 : Int) * 879528392181684470870263573113301029837284758515689466998793551570825954724607475704938805048646628762906886656634775390625 * 3880163023693259116277025 := rfl
  have hBridge15 : (q11EdgeS001G016082P03LogP5 * (q11EdgeS001G016082P03LogY ^ 2)) = N3.frac (21028576713337541916827954277762729815810560873224214159861043460612396010441272181994795244862889091160640150801177377527997404209515201) (3412713545631755457628544587168665461368815232842660508518831686665866100314926071805819871989346103898721306918280687253548606057592490840087890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3412713545631755457628544587168665461368815232842660508518831686665866100314926071805819871989346103898721306918280687253548606057592490840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3412713545631755457628544587168665461368815232842660508518831686665866100314926071805819871989346103898721306918280687253548606057592490840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21028576713337541916827954277762729815810560873224214159861043460612396010441272181994795244862889091160640150801177377527997404209515201 : Int) * 3412713545631755457628544587168665461368815232842660508518831686665866100314926071805819871989346103898721306918280687253548606057592490840087890625 = (21028576713337541916827954277762729815810560873224214159861043460612396010441272181994795244862889091160640150801177377527997404209515201 : Int) * 3412713545631755457628544587168665461368815232842660508518831686665866100314926071805819871989346103898721306918280687253548606057592490840087890625 := rfl
  have hBridge19 : (q11EdgeS001G016082P03LogP5 * (q11EdgeS001G016082P03LogY ^ 2)) = q11EdgeS001G016082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P03LogY ^ 2) 5 q11EdgeS001G016082P03LogP5 q11EdgeS001G016082P03LogP6 q11EdgeS001G016082P03LogP5_exact hBridge19
def q11EdgeS001G016082P03LogPositive : QI := ⟨((633600428065 : Rat) / 549755813888), ((158400107017 : Rat) / 137438953472)⟩
theorem q11EdgeS001G016082P03LogPositive_exact : logPos q11EdgeS001G016082P03LogArgument q11EdgeS001G016082P03LogK = q11EdgeS001G016082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G016082P03LogArgument q11EdgeS001G016082P03LogK q11EdgeS001G016082P03LogDown q11EdgeS001G016082P03LogUp q11EdgeS001G016082P03LogY q11EdgeS001G016082P03LogH0 q11EdgeS001G016082P03LogP6 q11EdgeS001G016082P03LogPositive
    q11EdgeS001G016082P03LogDown_exact q11EdgeS001G016082P03LogUp_exact q11EdgeS001G016082P03LogY_exact q11EdgeS001G016082P03LogH0_exact q11EdgeS001G016082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P03LogDown = N3.frac (870301313519) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082P03LogUp = N3.frac (54393832095) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G016082P03LogY = N3.frac (-229210314257) (1969812941295) := rfl
  have hBridge7 : q11EdgeS001G016082P03LogH0 = N3.frac (22677284328870500816647537093384770066815786525415685115729710329619403009832527340242596077018118986768072316753583052146356) (22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375) := rfl
  have hBridge8 : q11EdgeS001G016082P03LogP6 = N3.frac (21028576713337541916827954277762729815810560873224214159861043460612396010441272181994795244862889091160640150801177377527997404209515201) (3412713545631755457628544587168665461368815232842660508518831686665866100314926071805819871989346103898721306918280687253548606057592490840087890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (870301313519 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 870301313518 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G016082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1969812941295 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1969812941294 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-229210314257 : Int) * 1 < (0 : Int) * 1969812941295 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 229210314256 rfl
  have hBridge16 : q11EdgeS001G016082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G016082P03LogY) = N3.frac (229210314257) (1969812941295) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-229210314257) (1969812941295))
  have hInt18 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44467664501667231686209544024192666401343717432658777729772771958929337162307542538105729535692001758305387414382468014728910321337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-229210314257 : Int) * (22677284328870500816647537093384770066815786525415685115729710329619403009832527340242596077018118986768072316753583052146356 : Int) * (44467664501667231686209544024192666401343717432658777729772771958929337162307542538105729535692001758305387414382468014728910321337890625 : Int) = (-5197867467515748830040757114379787502832533316819155302933364318523642419088445252597549809430838428440128280497190817413215477117397492 : Int) * 1969812941295 * 22574562065996568085670098376574726432490308801902696319635701156984532837931591876426762662915263471581276757520292568359375 := rfl
  have hBridge22 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogH0) = N3.frac (-5197867467515748830040757114379787502832533316819155302933364318523642419088445252597549809430838428440128280497190817413215477117397492) (44467664501667231686209544024192666401343717432658777729772771958929337162307542538105729535692001758305387414382468014728910321337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (44467664501667231686209544024192666401343717432658777729772771958929337162307542538105729535692001758305387414382468014728910321337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44467664501667231686209544024192666401343717432658777729772771958929337162307542538105729535692001758305387414382468014728910321337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5197867467515748830040757114379787502832533316819155302933364318523642419088445252597549809430838428440128280497190817413215477117397492 : Int) * (44467664501667231686209544024192666401343717432658777729772771958929337162307542538105729535692001758305387414382468014728910321337890625 : Int) = (-10395734935031497660081514228759575005665066633638310605866728637047284838176890505195099618861676856880256560994381634826430954234794984 : Int) * 1 * 44467664501667231686209544024192666401343717432658777729772771958929337162307542538105729535692001758305387414382468014728910321337890625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogH0)) = N3.frac (-10395734935031497660081514228759575005665066633638310605866728637047284838176890505195099618861676856880256560994381634826430954234794984) (44467664501667231686209544024192666401343717432658777729772771958929337162307542538105729535692001758305387414382468014728910321337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3412713545631755457628544587168665461368815232842660508518831686665866100314926071805819871989346103898721306918280687253548606057592490840087890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6722407307118176416945452158800760428718784130595201380238620248608335534939976051294302414142294231824488884370184912763306595124553518548218873328343505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (229210314257 : Int) * (21028576713337541916827954277762729815810560873224214159861043460612396010441272181994795244862889091160640150801177377527997404209515201 : Int) * (6722407307118176416945452158800760428718784130595201380238620248608335534939976051294302414142294231824488884370184912763306595124553518548218873328343505859375 : Int) = (4819966676841530186072045556608422767964122384931150464403619007058902091222977050077899115213392073461867449834429737028791414834743233890828520657 : Int) * 1969812941295 * 3412713545631755457628544587168665461368815232842660508518831686665866100314926071805819871989346103898721306918280687253548606057592490840087890625 := rfl
  have hBridge32 : ((-q11EdgeS001G016082P03LogY) * q11EdgeS001G016082P03LogP6) = N3.frac (4819966676841530186072045556608422767964122384931150464403619007058902091222977050077899115213392073461867449834429737028791414834743233890828520657) (6722407307118176416945452158800760428718784130595201380238620248608335534939976051294302414142294231824488884370184912763306595124553518548218873328343505859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1969812941295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-229210314257 : Int) * (-229210314257 : Int) * (3880163023693259116277025 : Int) = (52537368161792697462049 : Int) * 1969812941295 * 1969812941295 := rfl
  have hBridge37 : (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) = N3.frac (52537368161792697462049) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G016082P03LogY ^ 2) = (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogY) := pow_two q11EdgeS001G016082P03LogY
  have hBridge39 : (q11EdgeS001G016082P03LogY ^ 2) = N3.frac (52537368161792697462049) (3880163023693259116277025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3880163023693259116277025 - (52537368161792697462049 : Int) * 1) * (3880163023693259116277025 : Int) = (3827625655531466418814976 : Int) * 1 * 3880163023693259116277025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G016082P03LogY ^ 2)) = N3.frac (3827625655531466418814976) (3880163023693259116277025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6722407307118176416945452158800760428718784130595201380238620248608335534939976051294302414142294231824488884370184912763306595124553518548218873328343505859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3880163023693259116277025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6631385980057689221327200457532796003297053133370143281166041566694606403661125767102217215724845836787315450070941871932238378728253852290793655500800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3827625655531466418814976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4819966676841530186072045556608422767964122384931150464403619007058902091222977050077899115213392073461867449834429737028791414834743233890828520657 : Int) * 3880163023693259116277025 * (6631385980057689221327200457532796003297053133370143281166041566694606403661125767102217215724845836787315450070941871932238378728253852290793655500800000000000 : Int) = (4819966676841530186072045556608422767964122384931150464403619007058902091222977050077899115213392073461867449834429737028791414834743233890828520657 : Int) * 6722407307118176416945452158800760428718784130595201380238620248608335534939976051294302414142294231824488884370184912763306595124553518548218873328343505859375 * (3827625655531466418814976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G016082P03LogY) * q11EdgeS001G016082P03LogP6) / ((1 : Rat) - (q11EdgeS001G016082P03LogY ^ 2))) = N3.frac (4819966676841530186072045556608422767964122384931150464403619007058902091222977050077899115213392073461867449834429737028791414834743233890828520657) (6631385980057689221327200457532796003297053133370143281166041566694606403661125767102217215724845836787315450070941871932238378728253852290793655500800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6631385980057689221327200457532796003297053133370143281166041566694606403661125767102217215724845836787315450070941871932238378728253852290793655500800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3315692990028844610663600228766398001648526566685071640583020783347303201830562883551108607862422918393657725035470935966119189364126926145396827750400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4819966676841530186072045556608422767964122384931150464403619007058902091222977050077899115213392073461867449834429737028791414834743233890828520657 : Int) * (3315692990028844610663600228766398001648526566685071640583020783347303201830562883551108607862422918393657725035470935966119189364126926145396827750400000000000 : Int) = (4819966676841530186072045556608422767964122384931150464403619007058902091222977050077899115213392073461867449834429737028791414834743233890828520657 : Int) * 1 * 6631385980057689221327200457532796003297053133370143281166041566694606403661125767102217215724845836787315450070941871932238378728253852290793655500800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G016082P03LogY) * q11EdgeS001G016082P03LogP6) / ((1 : Rat) - (q11EdgeS001G016082P03LogY ^ 2)))) = N3.frac (4819966676841530186072045556608422767964122384931150464403619007058902091222977050077899115213392073461867449834429737028791414834743233890828520657) (3315692990028844610663600228766398001648526566685071640583020783347303201830562883551108607862422918393657725035470935966119189364126926145396827750400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G016082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G016082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G016082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G016082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((54393832095 : Int) * 1099511627776 - (870301313519 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G016082P03LogUp - q11EdgeS001G016082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (870301313519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (870301313519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (870301313519 : Int) = (1 : Int) * 1099511627776 * (870301313519 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G016082P03LogUp - q11EdgeS001G016082P03LogDown) / q11EdgeS001G016082P03LogDown) = N3.frac (1) (870301313519) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (44467664501667231686209544024192666401343717432658777729772771958929337162307542538105729535692001758305387414382468014728910321337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3315692990028844610663600228766398001648526566685071640583020783347303201830562883551108607862422918393657725035470935966119189364126926145396827750400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4641970186040382454929040320272957202307937193359100296816229096686224482562788036971552051007392085751120815049659310352566865109777696603555558850560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-10395734935031497660081514228759575005665066633638310605866728637047284838176890505195099618861676856880256560994381634826430954234794984 : Int) * 3315692990028844610663600228766398001648526566685071640583020783347303201830562883551108607862422918393657725035470935966119189364126926145396827750400000000000 - (4819966676841530186072045556608422767964122384931150464403619007058902091222977050077899115213392073461867449834429737028791414834743233890828520657 : Int) * 44467664501667231686209544024192666401343717432658777729772771958929337162307542538105729535692001758305387414382468014728910321337890625) * (4641970186040382454929040320272957202307937193359100296816229096686224482562788036971552051007392085751120815049659310352566865109777696603555558850560000000000 : Int) = (-1085208593063965299538616337885196006800466031032218582353504936982150160422649057466489542512508397006737714887171069625077704063323307597664322376609985080203 : Int) * 44467664501667231686209544024192666401343717432658777729772771958929337162307542538105729535692001758305387414382468014728910321337890625 * 3315692990028844610663600228766398001648526566685071640583020783347303201830562883551108607862422918393657725035470935966119189364126926145396827750400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P03LogY) * q11EdgeS001G016082P03LogP6) / ((1 : Rat) - (q11EdgeS001G016082P03LogY ^ 2))))) = N3.frac (-1085208593063965299538616337885196006800466031032218582353504936982150160422649057466489542512508397006737714887171069625077704063323307597664322376609985080203) (4641970186040382454929040320272957202307937193359100296816229096686224482562788036971552051007392085751120815049659310352566865109777696603555558850560000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G016082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4641970186040382454929040320272957202307937193359100296816229096686224482562788036971552051007392085751120815049659310352566865109777696603555558850560000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (226658700490253049557082046888327988393942245769487319180479936361632054812636134617751564990595316687066446047346646013308928960438364091970486272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1085208593063965299538616337885196006800466031032218582353504936982150160422649057466489542512508397006737714887171069625077704063323307597664322376609985080203 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4641970186040382454929040320272957202307937193359100296816229096686224482562788036971552051007392085751120815049659310352566865109777696603555558850560000000000) * (226658700490253049557082046888327988393942245769487319180479936361632054812636134617751564990595316687066446047346646013308928960438364091970486272000000000000000000000 : Int) = (261226977555198559288389085638980336968194623068533434096586297012151240845230229422017904454585696652089242710696847437169764554338284343056067031157048853869694537473 : Int) * 4641970186040382454929040320272957202307937193359100296816229096686224482562788036971552051007392085751120815049659310352566865109777696603555558850560000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P03LogY) * q11EdgeS001G016082P03LogP6) / ((1 : Rat) - (q11EdgeS001G016082P03LogY ^ 2))))) + ((q11EdgeS001G016082P03LogK : Rat) * L2.lo)) = N3.frac (261226977555198559288389085638980336968194623068533434096586297012151240845230229422017904454585696652089242710696847437169764554338284343056067031157048853869694537473) (226658700490253049557082046888327988393942245769487319180479936361632054812636134617751564990595316687066446047346646013308928960438364091970486272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (44467664501667231686209544024192666401343717432658777729772771958929337162307542538105729535692001758305387414382468014728910321337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3315692990028844610663600228766398001648526566685071640583020783347303201830562883551108607862422918393657725035470935966119189364126926145396827750400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (23209850930201912274645201601364786011539685966795501484081145483431122412813940184857760255036960428755604075248296551762834325548888483017777794252800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-10395734935031497660081514228759575005665066633638310605866728637047284838176890505195099618861676856880256560994381634826430954234794984 : Int) * 3315692990028844610663600228766398001648526566685071640583020783347303201830562883551108607862422918393657725035470935966119189364126926145396827750400000000000 + (4819966676841530186072045556608422767964122384931150464403619007058902091222977050077899115213392073461867449834429737028791414834743233890828520657 : Int) * 44467664501667231686209544024192666401343717432658777729772771958929337162307542538105729535692001758305387414382468014728910321337890625) * (23209850930201912274645201601364786011539685966795501484081145483431122412813940184857760255036960428755604075248296551762834325548888483017777794252800000000000 : Int) = (-5426042965252346964217300266820971396209812236409595198378488578409100136014420658055326033861451397420701085407389203827706503998213458180635206608578326111817 : Int) * 44467664501667231686209544024192666401343717432658777729772771958929337162307542538105729535692001758305387414382468014728910321337890625 * 3315692990028844610663600228766398001648526566685071640583020783347303201830562883551108607862422918393657725035470935966119189364126926145396827750400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P03LogY) * q11EdgeS001G016082P03LogP6) / ((1 : Rat) - (q11EdgeS001G016082P03LogY ^ 2))))) = N3.frac (-5426042965252346964217300266820971396209812236409595198378488578409100136014420658055326033861451397420701085407389203827706503998213458180635206608578326111817) (23209850930201912274645201601364786011539685966795501484081145483431122412813940184857760255036960428755604075248296551762834325548888483017777794252800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (23209850930201912274645201601364786011539685966795501484081145483431122412813940184857760255036960428755604075248296551762834325548888483017777794252800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (870301313519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (23209850930201912274645201601364786011539685966795501484081145483431122412813940184857760255036960428755604075248296551762834325548888483017777794252800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-5426042965252346964217300266820971396209812236409595198378488578409100136014420658055326033861451397420701085407389203827706503998213458180635206608578326111817 : Int) * 870301313519 + (1 : Int) * 23209850930201912274645201601364786011539685966795501484081145483431122412813940184857760255036960428755604075248296551762834325548888483017777794252800000000000) * (23209850930201912274645201601364786011539685966795501484081145483431122412813940184857760255036960428755604075248296551762834325548888483017777794252800000000000 : Int) = (-5426042965225678211028413799669780133845375793413677102995913865482607206002511906934513582147781401135584332565284725294998519685098454909300142237378326111817 : Int) * 23209850930201912274645201601364786011539685966795501484081145483431122412813940184857760255036960428755604075248296551762834325548888483017777794252800000000000 * 870301313519 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P03LogY) * q11EdgeS001G016082P03LogP6) / ((1 : Rat) - (q11EdgeS001G016082P03LogY ^ 2))))) + ((q11EdgeS001G016082P03LogUp - q11EdgeS001G016082P03LogDown) / q11EdgeS001G016082P03LogDown)) = N3.frac (-5426042965225678211028413799669780133845375793413677102995913865482607206002511906934513582147781401135584332565284725294998519685098454909300142237378326111817) (23209850930201912274645201601364786011539685966795501484081145483431122412813940184857760255036960428755604075248296551762834325548888483017777794252800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G016082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (23209850930201912274645201601364786011539685966795501484081145483431122412813940184857760255036960428755604075248296551762834325548888483017777794252800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (226658700490253049557082046888327988393942245769487319180479936361632054812636134617751564990595316687066446047346646013308928960438364091970486272000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-5426042965225678211028413799669780133845375793413677102995913865482607206002511906934513582147781401135584332565284725294998519685098454909300142237378326111817 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 23209850930201912274645201601364786011539685966795501484081145483431122412813940184857760255036960428755604075248296551762834325548888483017777794252800000000000) * (226658700490253049557082046888327988393942245769487319180479936361632054812636134617751564990595316687066446047346646013308928960438364091970486272000000000000000000000 : Int) = (261226977556117976150802050400861232717279044601249697580909443412168180289360069962689744056542615248454670077695329309121924796350146415151253928586437293862209728767 : Int) * 23209850930201912274645201601364786011539685966795501484081145483431122412813940184857760255036960428755604075248296551762834325548888483017777794252800000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P03LogY) * q11EdgeS001G016082P03LogP6) / ((1 : Rat) - (q11EdgeS001G016082P03LogY ^ 2))))) + ((q11EdgeS001G016082P03LogUp - q11EdgeS001G016082P03LogDown) / q11EdgeS001G016082P03LogDown)) + ((q11EdgeS001G016082P03LogK : Rat) * L2.hi)) = N3.frac (261226977556117976150802050400861232717279044601249697580909443412168180289360069962689744056542615248454670077695329309121924796350146415151253928586437293862209728767) (226658700490253049557082046888327988393942245769487319180479936361632054812636134617751564990595316687066446047346646013308928960438364091970486272000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (226658700490253049557082046888327988393942245769487319180479936361632054812636134617751564990595316687066446047346646013308928960438364091970486272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1267200856130 : Int) * 226658700490253049557082046888327988393942245769487319180479936361632054812636134617751564990595316687066446047346646013308928960438364091970486272000000000000000000000 ≤ (261226977555198559288389085638980336968194623068533434096586297012151240845230229422017904454585696652089242710696847437169764554338284343056067031157048853869694537473 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159069694989040646205505979712341205184754631934074090938558930613711107496120329748240089406521074663309029964935558750308343147060801289242446654622997492833659650048 rfl
  have hInt115 : (261226977555198559288389085638980336968194623068533434096586297012151240845230229422017904454585696652089242710696847437169764554338284343056067031157048853869694537473 : Int) * 1099511627776 < ((1267200856130 : Int)+1) * 226658700490253049557082046888327988393942245769487319180479936361632054812636134617751564990595316687066446047346646013308928960438364091970486272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67589005501212403351576067175986783209187613835413228241921005747920947316515804869511475584074242023757416082411087263000585813377562802728039617377002507166340349951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P03LogY) * q11EdgeS001G016082P03LogP6) / ((1 : Rat) - (q11EdgeS001G016082P03LogY ^ 2))))) + ((q11EdgeS001G016082P03LogK : Rat) * L2.lo))) = N3.frac (1267200856130) 1099511627776 := root129_rdn_cert (1267200856130 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (226658700490253049557082046888327988393942245769487319180479936361632054812636134617751564990595316687066446047346646013308928960438364091970486272000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1267200856136 : Int)-1) * 226658700490253049557082046888327988393942245769487319180479936361632054812636134617751564990595316687066446047346646013308928960438364091970486272000000000000000000000 < (261226977556117976150802050400861232717279044601249697580909443412168180289360069962689744056542615248454670077695329309121924796350146415151253928586437293862209728767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36685723534156914881887665783472444295247105483289650912738770994372414202349950051513745368420652846375346079149635177816266335044193236924048970990672728907623432191 rfl
  have hInt119 : (261226977556117976150802050400861232717279044601249697580909443412168180289360069962689744056542615248454670077695329309121924796350146415151253928586437293862209728767 : Int) * 1099511627776 ≤ (1267200856136 : Int) * 226658700490253049557082046888327988393942245769487319180479936361632054812636134617751564990595316687066446047346646013308928960438364091970486272000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 189972976956096134675194381104855544098695140286197668267741165367259640610286184566237819622174663840691099968197010835492662625394170855046437301009327271092376567808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P03LogY) * q11EdgeS001G016082P03LogP6) / ((1 : Rat) - (q11EdgeS001G016082P03LogY ^ 2))))) + ((q11EdgeS001G016082P03LogUp - q11EdgeS001G016082P03LogDown) / q11EdgeS001G016082P03LogDown)) + ((q11EdgeS001G016082P03LogK : Rat) * L2.hi))) = N3.frac (1267200856136) 1099511627776 := root129_rup_cert (1267200856136 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G016082P03LogPositive.lo = N3.frac (633600428065) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G016082P03LogPositive.hi = N3.frac (158400107017) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1267200856130 : Int) * 549755813888 = (633600428065 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS001G016082P03LogY) * q11EdgeS001G016082P03LogP6) / ((1 : Rat) - (q11EdgeS001G016082P03LogY ^ 2))))) + ((q11EdgeS001G016082P03LogK : Rat) * L2.lo))) = q11EdgeS001G016082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1267200856136 : Int) * 137438953472 = (158400107017 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G016082P03LogY * q11EdgeS001G016082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS001G016082P03LogY) * q11EdgeS001G016082P03LogP6) / ((1 : Rat) - (q11EdgeS001G016082P03LogY ^ 2))))) + ((q11EdgeS001G016082P03LogUp - q11EdgeS001G016082P03LogDown) / q11EdgeS001G016082P03LogDown)) + ((q11EdgeS001G016082P03LogK : Rat) * L2.hi))) = q11EdgeS001G016082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G016082P03LogValue : QI := ⟨((633600428065 : Rat) / 549755813888), ((158400107017 : Rat) / 137438953472)⟩
theorem q11EdgeS001G016082P03LogValue_exact : logI q11EdgeS001G016082P03LogArgument = q11EdgeS001G016082P03LogValue := by
  refine q11LogI082_exact q11EdgeS001G016082P03LogArgument q11EdgeS001G016082P03LogK q11EdgeS001G016082P03LogPositive q11EdgeS001G016082P03LogValue q11EdgeS001G016082P03LogK_exact q11EdgeS001G016082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P03LogArgument = N3.frac (1212331897227121790267442692853359667121) (382905608959062837246351492672751562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (382905608959062837246351492672751562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 382905608959062837246351492672751562499 rfl
  have hInt7 : (0 : Int) * 382905608959062837246351492672751562500 < (1212331897227121790267442692853359667121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212331897227121790267442692853359667120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G016082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P03LogPositive.lo = N3.frac (633600428065) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G016082P03LogPositive.hi = N3.frac (158400107017) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G016082P03LogValue.lo = N3.frac (633600428065) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G016082P03LogValue.hi = N3.frac (158400107017) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (633600428065 : Int) * 549755813888 = (633600428065 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G016082P03LogPositive.lo = q11EdgeS001G016082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (158400107017 : Int) * 137438953472 = (158400107017 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G016082P03LogPositive.hi = q11EdgeS001G016082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G016082P03AtanMagnitude : Rat := ((34764500255791495239 : Rat) / 1939437854687500000)
def q11EdgeS001G016082P03AtanReduced : Rat := ((1939437854687500000 : Rat) / 34764500255791495239)
def q11EdgeS001G016082P03AtanRatio : Rat := ((1939437854687500000 : Rat) / 34764500255791495239)
def q11EdgeS001G016082P03AtanDown : Rat := ((61339425473 : Rat) / 1099511627776)
def q11EdgeS001G016082P03AtanUp : Rat := ((30669712737 : Rat) / 549755813888)
def q11EdgeS001G016082P03AtanIndex : Nat := 0
theorem q11EdgeS001G016082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G016082P03AtanArgument = q11EdgeS001G016082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS001G016082P03AtanArgument = N3.frac (34764500255791495239) (1939437854687500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1939437854687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1939437854687499999 rfl
  have hInt5 : (0 : Int) * 1939437854687500000 ≤ (34764500255791495239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34764500255791495239 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G016082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G016082P03AtanMagnitude = N3.frac (34764500255791495239) (1939437854687500000) := rfl
  have hInt8 : (1939437854687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1939437854687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34764500255791495239 : Int) * 1939437854687500000 = (34764500255791495239 : Int) * 1939437854687500000 := rfl
  have hBridge11 : q11EdgeS001G016082P03AtanArgument = q11EdgeS001G016082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G016082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS001G016082P03AtanMagnitude = q11EdgeS001G016082P03AtanReduced := by
  have hBridge1 : q11EdgeS001G016082P03AtanMagnitude = N3.frac (34764500255791495239) (1939437854687500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1939437854687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1939437854687499999 rfl
  have hInt5 : (1 : Int) * 1939437854687500000 < (34764500255791495239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32825062401103995238 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G016082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1939437854687500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34764500255791495239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34764500255791495239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1939437854687500000 * (34764500255791495239 : Int) = (1939437854687500000 : Int) * 1 * (34764500255791495239 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G016082P03AtanMagnitude) = N3.frac (1939437854687500000) (34764500255791495239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G016082P03AtanReduced = N3.frac (1939437854687500000) (34764500255791495239) := rfl
  have hInt14 : (34764500255791495239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34764500255791495239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1939437854687500000 : Int) * 34764500255791495239 = (1939437854687500000 : Int) * 34764500255791495239 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G016082P03AtanMagnitude) = q11EdgeS001G016082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G016082P03AtanIndex_exact : atIdx q11EdgeS001G016082P03AtanReduced = q11EdgeS001G016082P03AtanIndex := by
  have hBridge1 : q11EdgeS001G016082P03AtanReduced = N3.frac (1939437854687500000) (34764500255791495239) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34764500255791495239 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34764500255791495238 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1939437854687500000 : Int) * 8 < (1 : Int) * 34764500255791495239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19248997418291495238 rfl
  have hBridge13 : q11EdgeS001G016082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G016082P03AtanIndex]
theorem q11EdgeS001G016082P03AtanRatio_exact : (q11EdgeS001G016082P03AtanReduced - (q11EdgeS001G016082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS001G016082P03AtanReduced * ((q11EdgeS001G016082P03AtanIndex : Rat) / 4)) = q11EdgeS001G016082P03AtanRatio := by
  have hBridge1 : q11EdgeS001G016082P03AtanReduced = N3.frac (1939437854687500000) (34764500255791495239) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G016082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G016082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G016082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G016082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34764500255791495239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34764500255791495239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1939437854687500000 : Int) * 1 - (0 : Int) * 34764500255791495239) * (34764500255791495239 : Int) = (1939437854687500000 : Int) * 34764500255791495239 * 1 := rfl
  have hBridge16 : (q11EdgeS001G016082P03AtanReduced - ((q11EdgeS001G016082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1939437854687500000) (34764500255791495239) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34764500255791495239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1939437854687500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34764500255791495239 * 1 := rfl
  have hBridge22 : (q11EdgeS001G016082P03AtanReduced * ((q11EdgeS001G016082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G016082P03AtanReduced * ((q11EdgeS001G016082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34764500255791495239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34764500255791495239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1939437854687500000 : Int) * 1 * (34764500255791495239 : Int) = (1939437854687500000 : Int) * 34764500255791495239 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P03AtanReduced - ((q11EdgeS001G016082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P03AtanReduced * ((q11EdgeS001G016082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1939437854687500000) (34764500255791495239) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G016082P03AtanRatio = N3.frac (1939437854687500000) (34764500255791495239) := rfl
  have hInt35 : (34764500255791495239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34764500255791495239 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1939437854687500000 : Int) * 34764500255791495239 = (1939437854687500000 : Int) * 34764500255791495239 := rfl
  have hBridge38 : ((q11EdgeS001G016082P03AtanReduced - ((q11EdgeS001G016082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G016082P03AtanReduced * ((q11EdgeS001G016082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G016082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G016082P03AtanDown_exact : rdn q11EdgeS001G016082P03AtanRatio = q11EdgeS001G016082P03AtanDown := by
  have hBridge1 : q11EdgeS001G016082P03AtanRatio = N3.frac (1939437854687500000) (34764500255791495239) := rfl
  have hInt2 : 0 < (34764500255791495239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (61339425473 : Int) * 34764500255791495239 ≤ (1939437854687500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 31634617960125176953 rfl
  have hInt4 : (1939437854687500000 : Int) * 1099511627776 < ((61339425473 : Int)+1) * 34764500255791495239 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3129882295666318285 rfl
  have hBridge5 : (rdn q11EdgeS001G016082P03AtanRatio) = N3.frac (61339425473) 1099511627776 := root129_rdn_cert (61339425473 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61339425473 : Int) * 1099511627776 = (61339425473 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G016082P03AtanRatio) = q11EdgeS001G016082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G016082P03AtanUp_exact : rup q11EdgeS001G016082P03AtanRatio = q11EdgeS001G016082P03AtanUp := by
  have hBridge1 : q11EdgeS001G016082P03AtanRatio = N3.frac (1939437854687500000) (34764500255791495239) := rfl
  have hInt2 : 0 < (34764500255791495239 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((61339425474 : Int)-1) * 34764500255791495239 < (1939437854687500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31634617960125176952 rfl
  have hInt4 : (1939437854687500000 : Int) * 1099511627776 ≤ (61339425474 : Int) * 34764500255791495239 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3129882295666318286 rfl
  have hBridge5 : (rup q11EdgeS001G016082P03AtanRatio) = N3.frac (61339425474) 1099511627776 := root129_rup_cert (61339425474 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G016082P03AtanUp = N3.frac (30669712737) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (61339425474 : Int) * 549755813888 = (30669712737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G016082P03AtanRatio) = q11EdgeS001G016082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G016082P03AtanH0 : Rat := ((8938230728691355859920575262052846296275375980873298248989255030510860524385912227344866583652831058764077327601586610038853 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G016082P03AtanH1 : Rat := ((2462468313378046197799181873476838097801415483238138114419011621115802567152328195427365319674598203 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G016082P03AtanH2 : Rat := ((1221709614481735258446335912695782882776622508559361723425000019302296793413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G016082P03AtanH3 : Rat := ((144339310701638871984304929182995113916921192903999 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G016082P03AtanH4 : Rat := ((13264321289704701430304375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G016082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G016082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G016082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G016082P03AtanP1 : Rat := ((3762525117357721273729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G016082P03AtanP2 : Rat := ((14156595258747734243709154012264298145565441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G016082P03AtanP3 : Rat := ((53264545237305579346421853037118176893750709549705479207443599489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G016082P03AtanP4 : Rat := ((200409189319998828662033558541640174466984446371269465990845964497147915040133613524481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G016082P03AtanP5 : Rat := ((754044608565794373722027052671581724233149077615368332779297638903540370676844049077703929273601764243659649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G016082P03AtanP6 : Rat := ((2837111779336972476011052749098853553410864955247005931097832825940668478925692789312935173663488240296782890202647430952641061121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G016082P03AtanH6_exact : hsum (-q11EdgeS001G016082P03AtanDown ^ 2) 6 0 = q11EdgeS001G016082P03AtanH6 := by
  have hBridge1 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61339425473 : Int) * (61339425473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3762525117357721273729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03AtanDown ^ 2) = (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) := pow_two q11EdgeS001G016082P03AtanDown
  have hBridge8 : (q11EdgeS001G016082P03AtanDown ^ 2) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P03AtanDown ^ 2)) = N3.frac (-3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G016082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G016082P03AtanH5_exact : hsum (-q11EdgeS001G016082P03AtanDown ^ 2) 5 1 = q11EdgeS001G016082P03AtanH5 := by
  have hBridge1 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61339425473 : Int) * (61339425473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3762525117357721273729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03AtanDown ^ 2) = (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) := pow_two q11EdgeS001G016082P03AtanDown
  have hBridge8 : (q11EdgeS001G016082P03AtanDown ^ 2) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P03AtanDown ^ 2)) = N3.frac (-3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3762525117357721273729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH6)) = q11EdgeS001G016082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P03AtanDown ^ 2) 5 0 q11EdgeS001G016082P03AtanH6 q11EdgeS001G016082P03AtanH5 q11EdgeS001G016082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_09f2a5ff67356eba : q11EdgeS001G016082P03AtanH4 = N3.frac (13264321289704701430304375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P03AtanH4_exact : hsum (-q11EdgeS001G016082P03AtanDown ^ 2) 4 2 = q11EdgeS001G016082P03AtanH4 := by
  have hBridge1 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61339425473 : Int) * (61339425473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3762525117357721273729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03AtanDown ^ 2) = (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) := pow_two q11EdgeS001G016082P03AtanDown
  have hBridge8 : (q11EdgeS001G016082P03AtanDown ^ 2) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P03AtanDown ^ 2)) = N3.frac (-3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P03AtanH4 = N3.frac (13264321289704701430304375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09f2a5ff67356eba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3762525117357721273729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3762525117357721273729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH5) = N3.frac (-3762525117357721273729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3762525117357721273729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13264321289704701430304375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH5)) = N3.frac (13264321289704701430304375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13264321289704701430304375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13264321289704701430304375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH5)) = q11EdgeS001G016082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P03AtanDown ^ 2) 4 1 q11EdgeS001G016082P03AtanH5 q11EdgeS001G016082P03AtanH4 q11EdgeS001G016082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_acf73a797714869c : q11EdgeS001G016082P03AtanH3 = N3.frac (144339310701638871984304929182995113916921192903999) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P03AtanH3_exact : hsum (-q11EdgeS001G016082P03AtanDown ^ 2) 3 3 = q11EdgeS001G016082P03AtanH3 := by
  have hBridge1 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61339425473 : Int) * (61339425473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3762525117357721273729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03AtanDown ^ 2) = (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) := pow_two q11EdgeS001G016082P03AtanDown
  have hBridge8 : (q11EdgeS001G016082P03AtanDown ^ 2) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P03AtanDown ^ 2)) = N3.frac (-3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P03AtanH3 = N3.frac (144339310701638871984304929182995113916921192903999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_acf73a797714869c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P03AtanH4 = N3.frac (13264321289704701430304375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_09f2a5ff67356eba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3762525117357721273729 : Int) * (13264321289704701430304375 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-49907342017216702551409893702415004145161264375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH4) = N3.frac (-49907342017216702551409893702415004145161264375) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-49907342017216702551409893702415004145161264375 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144339310701638871984304929182995113916921192903999 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH4)) = N3.frac (144339310701638871984304929182995113916921192903999) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144339310701638871984304929182995113916921192903999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144339310701638871984304929182995113916921192903999 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH4)) = q11EdgeS001G016082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P03AtanDown ^ 2) 3 2 q11EdgeS001G016082P03AtanH4 q11EdgeS001G016082P03AtanH3 q11EdgeS001G016082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2c438477ccbe050e : q11EdgeS001G016082P03AtanH2 = N3.frac (1221709614481735258446335912695782882776622508559361723425000019302296793413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P03AtanH2_exact : hsum (-q11EdgeS001G016082P03AtanDown ^ 2) 2 4 = q11EdgeS001G016082P03AtanH2 := by
  have hBridge1 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61339425473 : Int) * (61339425473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3762525117357721273729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03AtanDown ^ 2) = (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) := pow_two q11EdgeS001G016082P03AtanDown
  have hBridge8 : (q11EdgeS001G016082P03AtanDown ^ 2) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P03AtanDown ^ 2)) = N3.frac (-3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P03AtanH2 = N3.frac (1221709614481735258446335912695782882776622508559361723425000019302296793413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c438477ccbe050e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P03AtanH3 = N3.frac (144339310701638871984304929182995113916921192903999) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_acf73a797714869c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3762525117357721273729 : Int) * (144339310701638871984304929182995113916921192903999 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-543080281937016390977851063811929738364766395088442910654615638697742271 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH3) = N3.frac (-543080281937016390977851063811929738364766395088442910654615638697742271) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-543080281937016390977851063811929738364766395088442910654615638697742271 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221709614481735258446335912695782882776622508559361723425000019302296793413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH3)) = N3.frac (1221709614481735258446335912695782882776622508559361723425000019302296793413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221709614481735258446335912695782882776622508559361723425000019302296793413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221709614481735258446335912695782882776622508559361723425000019302296793413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH3)) = q11EdgeS001G016082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P03AtanDown ^ 2) 2 3 q11EdgeS001G016082P03AtanH3 q11EdgeS001G016082P03AtanH2 q11EdgeS001G016082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7d1a1f9aba5977d4 : q11EdgeS001G016082P03AtanH1 = N3.frac (2462468313378046197799181873476838097801415483238138114419011621115802567152328195427365319674598203) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P03AtanH1_exact : hsum (-q11EdgeS001G016082P03AtanDown ^ 2) 1 5 = q11EdgeS001G016082P03AtanH1 := by
  have hBridge1 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61339425473 : Int) * (61339425473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3762525117357721273729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03AtanDown ^ 2) = (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) := pow_two q11EdgeS001G016082P03AtanDown
  have hBridge8 : (q11EdgeS001G016082P03AtanDown ^ 2) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P03AtanDown ^ 2)) = N3.frac (-3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P03AtanH1 = N3.frac (2462468313378046197799181873476838097801415483238138114419011621115802567152328195427365319674598203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d1a1f9aba5977d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P03AtanH2 = N3.frac (1221709614481735258446335912695782882776622508559361723425000019302296793413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2c438477ccbe050e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3762525117357721273729 : Int) * (1221709614481735258446335912695782882776622508559361723425000019302296793413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4596713110604947367068197148994594564708240083795834869821435918861216124311639849155890737147077 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH2) = N3.frac (-4596713110604947367068197148994594564708240083795834869821435918861216124311639849155890737147077) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4596713110604947367068197148994594564708240083795834869821435918861216124311639849155890737147077 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462468313378046197799181873476838097801415483238138114419011621115802567152328195427365319674598203 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH2)) = N3.frac (2462468313378046197799181873476838097801415483238138114419011621115802567152328195427365319674598203) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462468313378046197799181873476838097801415483238138114419011621115802567152328195427365319674598203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462468313378046197799181873476838097801415483238138114419011621115802567152328195427365319674598203 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH2)) = q11EdgeS001G016082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P03AtanDown ^ 2) 1 4 q11EdgeS001G016082P03AtanH2 q11EdgeS001G016082P03AtanH1 q11EdgeS001G016082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_da6abf846e982f72 : q11EdgeS001G016082P03AtanH0 = N3.frac (8938230728691355859920575262052846296275375980873298248989255030510860524385912227344866583652831058764077327601586610038853) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P03AtanH0_exact : hsum (-q11EdgeS001G016082P03AtanDown ^ 2) 0 6 = q11EdgeS001G016082P03AtanH0 := by
  have hBridge1 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (61339425473 : Int) * (61339425473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3762525117357721273729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G016082P03AtanDown ^ 2) = (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) := pow_two q11EdgeS001G016082P03AtanDown
  have hBridge8 : (q11EdgeS001G016082P03AtanDown ^ 2) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G016082P03AtanDown ^ 2)) = N3.frac (-3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G016082P03AtanH0 = N3.frac (8938230728691355859920575262052846296275375980873298248989255030510860524385912227344866583652831058764077327601586610038853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da6abf846e982f72
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G016082P03AtanH1 = N3.frac (2462468313378046197799181873476838097801415483238138114419011621115802567152328195427365319674598203) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7d1a1f9aba5977d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3762525117357721273729 : Int) * (2462468313378046197799181873476838097801415483238138114419011621115802567152328195427365319674598203 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-9265098879782403237184668937589848277054591279961222968979639902483485902442512046854565462846527161327163283983454508987 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH1) = N3.frac (-9265098879782403237184668937589848277054591279961222968979639902483485902442512046854565462846527161327163283983454508987) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-9265098879782403237184668937589848277054591279961222968979639902483485902442512046854565462846527161327163283983454508987 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938230728691355859920575262052846296275375980873298248989255030510860524385912227344866583652831058764077327601586610038853 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH1)) = N3.frac (8938230728691355859920575262052846296275375980873298248989255030510860524385912227344866583652831058764077327601586610038853) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938230728691355859920575262052846296275375980873298248989255030510860524385912227344866583652831058764077327601586610038853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938230728691355859920575262052846296275375980873298248989255030510860524385912227344866583652831058764077327601586610038853 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G016082P03AtanDown ^ 2)) * q11EdgeS001G016082P03AtanH1)) = q11EdgeS001G016082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G016082P03AtanDown ^ 2) 0 5 q11EdgeS001G016082P03AtanH1 q11EdgeS001G016082P03AtanH0 q11EdgeS001G016082P03AtanH1_exact hBridge33
theorem q11EdgeS001G016082P03AtanP0_exact : (q11EdgeS001G016082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G016082P03AtanP0 := by
  have hBridge1 : q11EdgeS001G016082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G016082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1bb3b6b8dc9aa813 : q11EdgeS001G016082P03AtanP1 = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P03AtanP1_exact : (q11EdgeS001G016082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G016082P03AtanP1 := by
  have hBridge1 : q11EdgeS001G016082P03AtanP1 = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1bb3b6b8dc9aa813
  have hBridge2 : q11EdgeS001G016082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61339425473 : Int) * (61339425473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3762525117357721273729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P03AtanDown ^ 2) = (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) := pow_two q11EdgeS001G016082P03AtanDown
  have hBridge10 : (q11EdgeS001G016082P03AtanDown ^ 2) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3762525117357721273729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3762525117357721273729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P03AtanP0 * (q11EdgeS001G016082P03AtanDown ^ 2)) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3762525117357721273729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3762525117357721273729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P03AtanP0 * (q11EdgeS001G016082P03AtanDown ^ 2)) = q11EdgeS001G016082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P03AtanDown ^ 2) 0 q11EdgeS001G016082P03AtanP0 q11EdgeS001G016082P03AtanP1 q11EdgeS001G016082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_62d7dad23a736f59 : q11EdgeS001G016082P03AtanP2 = N3.frac (14156595258747734243709154012264298145565441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P03AtanP2_exact : (q11EdgeS001G016082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G016082P03AtanP2 := by
  have hBridge1 : q11EdgeS001G016082P03AtanP2 = N3.frac (14156595258747734243709154012264298145565441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_62d7dad23a736f59
  have hBridge2 : q11EdgeS001G016082P03AtanP1 = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1bb3b6b8dc9aa813
  have hBridge3 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61339425473 : Int) * (61339425473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3762525117357721273729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P03AtanDown ^ 2) = (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) := pow_two q11EdgeS001G016082P03AtanDown
  have hBridge10 : (q11EdgeS001G016082P03AtanDown ^ 2) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3762525117357721273729 : Int) * (3762525117357721273729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (14156595258747734243709154012264298145565441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P03AtanP1 * (q11EdgeS001G016082P03AtanDown ^ 2)) = N3.frac (14156595258747734243709154012264298145565441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14156595258747734243709154012264298145565441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (14156595258747734243709154012264298145565441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P03AtanP1 * (q11EdgeS001G016082P03AtanDown ^ 2)) = q11EdgeS001G016082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P03AtanDown ^ 2) 1 q11EdgeS001G016082P03AtanP1 q11EdgeS001G016082P03AtanP2 q11EdgeS001G016082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_41992011e784101e : q11EdgeS001G016082P03AtanP3 = N3.frac (53264545237305579346421853037118176893750709549705479207443599489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P03AtanP3_exact : (q11EdgeS001G016082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G016082P03AtanP3 := by
  have hBridge1 : q11EdgeS001G016082P03AtanP3 = N3.frac (53264545237305579346421853037118176893750709549705479207443599489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41992011e784101e
  have hBridge2 : q11EdgeS001G016082P03AtanP2 = N3.frac (14156595258747734243709154012264298145565441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_62d7dad23a736f59
  have hBridge3 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61339425473 : Int) * (61339425473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3762525117357721273729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P03AtanDown ^ 2) = (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) := pow_two q11EdgeS001G016082P03AtanDown
  have hBridge10 : (q11EdgeS001G016082P03AtanDown ^ 2) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14156595258747734243709154012264298145565441 : Int) * (3762525117357721273729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (53264545237305579346421853037118176893750709549705479207443599489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P03AtanP2 * (q11EdgeS001G016082P03AtanDown ^ 2)) = N3.frac (53264545237305579346421853037118176893750709549705479207443599489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53264545237305579346421853037118176893750709549705479207443599489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (53264545237305579346421853037118176893750709549705479207443599489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P03AtanP2 * (q11EdgeS001G016082P03AtanDown ^ 2)) = q11EdgeS001G016082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P03AtanDown ^ 2) 2 q11EdgeS001G016082P03AtanP2 q11EdgeS001G016082P03AtanP3 q11EdgeS001G016082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cf43a9e7dfbc8465 : q11EdgeS001G016082P03AtanP4 = N3.frac (200409189319998828662033558541640174466984446371269465990845964497147915040133613524481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P03AtanP4_exact : (q11EdgeS001G016082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G016082P03AtanP4 := by
  have hBridge1 : q11EdgeS001G016082P03AtanP4 = N3.frac (200409189319998828662033558541640174466984446371269465990845964497147915040133613524481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf43a9e7dfbc8465
  have hBridge2 : q11EdgeS001G016082P03AtanP3 = N3.frac (53264545237305579346421853037118176893750709549705479207443599489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_41992011e784101e
  have hBridge3 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61339425473 : Int) * (61339425473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3762525117357721273729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P03AtanDown ^ 2) = (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) := pow_two q11EdgeS001G016082P03AtanDown
  have hBridge10 : (q11EdgeS001G016082P03AtanDown ^ 2) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53264545237305579346421853037118176893750709549705479207443599489 : Int) * (3762525117357721273729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (200409189319998828662033558541640174466984446371269465990845964497147915040133613524481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P03AtanP3 * (q11EdgeS001G016082P03AtanDown ^ 2)) = N3.frac (200409189319998828662033558541640174466984446371269465990845964497147915040133613524481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200409189319998828662033558541640174466984446371269465990845964497147915040133613524481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (200409189319998828662033558541640174466984446371269465990845964497147915040133613524481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P03AtanP3 * (q11EdgeS001G016082P03AtanDown ^ 2)) = q11EdgeS001G016082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P03AtanDown ^ 2) 3 q11EdgeS001G016082P03AtanP3 q11EdgeS001G016082P03AtanP4 q11EdgeS001G016082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_66660bbeeff72567 : q11EdgeS001G016082P03AtanP5 = N3.frac (754044608565794373722027052671581724233149077615368332779297638903540370676844049077703929273601764243659649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P03AtanP5_exact : (q11EdgeS001G016082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G016082P03AtanP5 := by
  have hBridge1 : q11EdgeS001G016082P03AtanP5 = N3.frac (754044608565794373722027052671581724233149077615368332779297638903540370676844049077703929273601764243659649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_66660bbeeff72567
  have hBridge2 : q11EdgeS001G016082P03AtanP4 = N3.frac (200409189319998828662033558541640174466984446371269465990845964497147915040133613524481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cf43a9e7dfbc8465
  have hBridge3 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61339425473 : Int) * (61339425473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3762525117357721273729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P03AtanDown ^ 2) = (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) := pow_two q11EdgeS001G016082P03AtanDown
  have hBridge10 : (q11EdgeS001G016082P03AtanDown ^ 2) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200409189319998828662033558541640174466984446371269465990845964497147915040133613524481 : Int) * (3762525117357721273729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (754044608565794373722027052671581724233149077615368332779297638903540370676844049077703929273601764243659649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P03AtanP4 * (q11EdgeS001G016082P03AtanDown ^ 2)) = N3.frac (754044608565794373722027052671581724233149077615368332779297638903540370676844049077703929273601764243659649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (754044608565794373722027052671581724233149077615368332779297638903540370676844049077703929273601764243659649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (754044608565794373722027052671581724233149077615368332779297638903540370676844049077703929273601764243659649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P03AtanP4 * (q11EdgeS001G016082P03AtanDown ^ 2)) = q11EdgeS001G016082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P03AtanDown ^ 2) 4 q11EdgeS001G016082P03AtanP4 q11EdgeS001G016082P03AtanP5 q11EdgeS001G016082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_39e7b762ef2ce362 : q11EdgeS001G016082P03AtanP6 = N3.frac (2837111779336972476011052749098853553410864955247005931097832825940668478925692789312935173663488240296782890202647430952641061121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P03AtanP6_exact : (q11EdgeS001G016082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G016082P03AtanP6 := by
  have hBridge1 : q11EdgeS001G016082P03AtanP6 = N3.frac (2837111779336972476011052749098853553410864955247005931097832825940668478925692789312935173663488240296782890202647430952641061121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_39e7b762ef2ce362
  have hBridge2 : q11EdgeS001G016082P03AtanP5 = N3.frac (754044608565794373722027052671581724233149077615368332779297638903540370676844049077703929273601764243659649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_66660bbeeff72567
  have hBridge3 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (61339425473 : Int) * (61339425473 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3762525117357721273729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G016082P03AtanDown ^ 2) = (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanDown) := pow_two q11EdgeS001G016082P03AtanDown
  have hBridge10 : (q11EdgeS001G016082P03AtanDown ^ 2) = N3.frac (3762525117357721273729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (754044608565794373722027052671581724233149077615368332779297638903540370676844049077703929273601764243659649 : Int) * (3762525117357721273729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2837111779336972476011052749098853553410864955247005931097832825940668478925692789312935173663488240296782890202647430952641061121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G016082P03AtanP5 * (q11EdgeS001G016082P03AtanDown ^ 2)) = N3.frac (2837111779336972476011052749098853553410864955247005931097832825940668478925692789312935173663488240296782890202647430952641061121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2837111779336972476011052749098853553410864955247005931097832825940668478925692789312935173663488240296782890202647430952641061121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2837111779336972476011052749098853553410864955247005931097832825940668478925692789312935173663488240296782890202647430952641061121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G016082P03AtanP5 * (q11EdgeS001G016082P03AtanDown ^ 2)) = q11EdgeS001G016082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G016082P03AtanDown ^ 2) 5 q11EdgeS001G016082P03AtanP5 q11EdgeS001G016082P03AtanP6 q11EdgeS001G016082P03AtanP5_exact hBridge19
def q11EdgeS001G016082P03AtanSeries : QI := ⟨((8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727 : Rat) / (45045 * 2 ^ 520)), ((8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G016082P03AtanShifted : QI := ⟨((8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727 : Rat) / (45045 * 2 ^ 520)), ((8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G016082P03AtanPositive : QI := ⟨((4467926622353871376842146961923951472732637553047715438964422938740234581349603127673270057228905300657878502960921573378188452574468228189850192624310061451161411894427249307 : Rat) / (859165191650390625 * 2 ^ 520)), ((4467926622356553497551143072243733902154423440639874795270152627254130741117243670611024349418272960005704373567744504337451318485102420134282384195797031679241274350957499749 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G016082P03AtanValue : QI := ⟨((1665832917453 : Rat) / 1099511627776), ((1665832917455 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3877b1d7a23074c7 : q11EdgeS001G016082P03AtanSeries.lo = N3.frac (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fdb4feafb2c930e8 : q11EdgeS001G016082P03AtanSeries.hi = N3.frac (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P03AtanSeries_exact : atser q11EdgeS001G016082P03AtanRatio = q11EdgeS001G016082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G016082P03AtanRatio q11EdgeS001G016082P03AtanDown q11EdgeS001G016082P03AtanUp q11EdgeS001G016082P03AtanH0 q11EdgeS001G016082P03AtanP6 q11EdgeS001G016082P03AtanSeries
    q11EdgeS001G016082P03AtanDown_exact q11EdgeS001G016082P03AtanUp_exact q11EdgeS001G016082P03AtanH0_exact q11EdgeS001G016082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P03AtanDown = N3.frac (61339425473) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G016082P03AtanUp = N3.frac (30669712737) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G016082P03AtanH0 = N3.frac (8938230728691355859920575262052846296275375980873298248989255030510860524385912227344866583652831058764077327601586610038853) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_da6abf846e982f72
  have hBridge7 : q11EdgeS001G016082P03AtanP6 = N3.frac (2837111779336972476011052749098853553410864955247005931097832825940668478925692789312935173663488240296782890202647430952641061121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_39e7b762ef2ce362
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (61339425473 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61339425473 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G016082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (61339425473 : Int) * (8938230728691355859920575262052846296275375980873298248989255030510860524385912227344866583652831058764077327601586610038853 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (548265937643041905588919953985978010377907502463831951399577806521811270252667362160339876477100950834518804726026527703032937227902469 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanH0) = N3.frac (548265937643041905588919953985978010377907502463831951399577806521811270252667362160339876477100950834518804726026527703032937227902469) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (61339425473 : Int) * (2837111779336972476011052749098853553410864955247005931097832825940668478925692789312935173663488240296782890202647430952641061121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (174026806547210644545732250427620895449186975870841200616964489698600615282862803954954277959811849296896429495246833958214439761151217335233 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanP6) = N3.frac (174026806547210644545732250427620895449186975870841200616964489698600615282862803954954277959811849296896429495246833958214439761151217335233) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (174026806547210644545732250427620895449186975870841200616964489698600615282862803954954277959811849296896429495246833958214439761151217335233 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (174026806547210644545732250427620895449186975870841200616964489698600615282862803954954277959811849296896429495246833958214439761151217335233 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanP6) / (13 : Rat)) = N3.frac (174026806547210644545732250427620895449186975870841200616964489698600615282862803954954277959811849296896429495246833958214439761151217335233) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((548265937643041905588919953985978010377907502463831951399577806521811270252667362160339876477100950834518804726026527703032937227902469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (174026806547210644545732250427620895449186975870841200616964489698600615282862803954954277959811849296896429495246833958214439761151217335233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanH0) - ((q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanP6) / (13 : Rat))) = N3.frac (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((548265937643041905588919953985978010377907502463831951399577806521811270252667362160339876477100950834518804726026527703032937227902469 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (174026806547210644545732250427620895449186975870841200616964489698600615282862803954954277959811849296896429495246833958214439761151217335233 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8616567024414669482802817011944829502911428505544329413923111413616200506755379870725738383352421379180660943096788672800274594634435120551501128189432245913417 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanH0) + ((q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanP6) / (13 : Rat))) = N3.frac (8616567024414669482802817011944829502911428505544329413923111413616200506755379870725738383352421379180660943096788672800274594634435120551501128189432245913417) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((30669712737 : Int) * 1099511627776 - (61339425473 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G016082P03AtanUp - q11EdgeS001G016082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8616567024414669482802817011944829502911428505544329413923111413616200506755379870725738383352421379180660943096788672800274594634435120551501128189432245913417 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanH0) + ((q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P03AtanUp - q11EdgeS001G016082P03AtanDown)) = N3.frac (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G016082P03AtanSeries.lo = N3.frac (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3877b1d7a23074c7
  have hBridge52 : q11EdgeS001G016082P03AtanSeries.hi = N3.frac (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdb4feafb2c930e8
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanH0) - ((q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanP6) / (13 : Rat))) = q11EdgeS001G016082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanH0) + ((q11EdgeS001G016082P03AtanDown * q11EdgeS001G016082P03AtanP6) / (13 : Rat))) + (q11EdgeS001G016082P03AtanUp - q11EdgeS001G016082P03AtanDown)) = q11EdgeS001G016082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a6e2df4a08bbdf67 : q11EdgeS001G016082P03AtanShifted.lo = N3.frac (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_616cf5eac38a0313 : q11EdgeS001G016082P03AtanShifted.hi = N3.frac (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P03AtanShifted_exact : atanS q11EdgeS001G016082P03AtanReduced = q11EdgeS001G016082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G016082P03AtanReduced q11EdgeS001G016082P03AtanRatio q11EdgeS001G016082P03AtanIndex q11EdgeS001G016082P03AtanSeries q11EdgeS001G016082P03AtanShifted
    q11EdgeS001G016082P03AtanIndex_exact q11EdgeS001G016082P03AtanRatio_exact q11EdgeS001G016082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P03AtanSeries.lo = N3.frac (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3877b1d7a23074c7
  have hBridge5 : q11EdgeS001G016082P03AtanSeries.hi = N3.frac (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fdb4feafb2c930e8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G016082P03AtanSeries.lo) = N3.frac (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G016082P03AtanSeries.hi) = N3.frac (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G016082P03AtanShifted.lo = N3.frac (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6e2df4a08bbdf67
  have hBridge17 : q11EdgeS001G016082P03AtanShifted.hi = N3.frac (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_616cf5eac38a0313
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G016082P03AtanSeries.lo) = q11EdgeS001G016082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G016082P03AtanSeries.hi) = q11EdgeS001G016082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G016082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_631508cc53c73a35 : q11EdgeS001G016082P03AtanPositive.lo = N3.frac (4467926622353871376842146961923951472732637553047715438964422938740234581349603127673270057228905300657878502960921573378188452574468228189850192624310061451161411894427249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2fa8597b15cb2c0e : q11EdgeS001G016082P03AtanPositive.hi = N3.frac (4467926622356553497551143072243733902154423440639874795270152627254130741117243670611024349418272960005704373567744504337451318485102420134282384195797031679241274350957499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G016082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G016082P03AtanPositive_exact : atanP q11EdgeS001G016082P03AtanMagnitude = q11EdgeS001G016082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G016082P03AtanMagnitude q11EdgeS001G016082P03AtanReduced q11EdgeS001G016082P03AtanShifted q11EdgeS001G016082P03AtanPositive
    q11EdgeS001G016082P03AtanReduced_exact q11EdgeS001G016082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P03AtanMagnitude = N3.frac (34764500255791495239) (1939437854687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1939437854687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1939437854687499999 rfl
  have hInt7 : (1 : Int) * 1939437854687500000 < (34764500255791495239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32825062401103995238 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G016082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G016082P03AtanShifted.lo = N3.frac (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a6e2df4a08bbdf67
  have hBridge24 : q11EdgeS001G016082P03AtanShifted.hi = N3.frac (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_616cf5eac38a0313
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8616567024555288646251800882007413550127461681786775017259455039106651232001704740700874725710740567593155938937683076912638355962760574615974669001054086891337 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4467926622353871376842146961923951472732637553047715438964422938740234581349603127673270057228905300657878502960921573378188452574468228189850192624310061451161411894427249307 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P03AtanShifted.hi) = N3.frac (4467926622353871376842146961923951472732637553047715438964422938740234581349603127673270057228905300657878502960921573378188452574468228189850192624310061451161411894427249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8616567024414668276797047639775062800986933042131523951057368628686680231191466259423474473113189971347514681600673045308018192573875790125433583411496112748727 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4467926622356553497551143072243733902154423440639874795270152627254130741117243670611024349418272960005704373567744504337451318485102420134282384195797031679241274350957499749 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P03AtanShifted.lo) = N3.frac (4467926622356553497551143072243733902154423440639874795270152627254130741117243670611024349418272960005704373567744504337451318485102420134282384195797031679241274350957499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G016082P03AtanPositive.lo = N3.frac (4467926622353871376842146961923951472732637553047715438964422938740234581349603127673270057228905300657878502960921573378188452574468228189850192624310061451161411894427249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_631508cc53c73a35
  have hBridge46 : q11EdgeS001G016082P03AtanPositive.hi = N3.frac (4467926622356553497551143072243733902154423440639874795270152627254130741117243670611024349418272960005704373567744504337451318485102420134282384195797031679241274350957499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fa8597b15cb2c0e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4467926622353871376842146961923951472732637553047715438964422938740234581349603127673270057228905300657878502960921573378188452574468228189850192624310061451161411894427249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4467926622353871376842146961923951472732637553047715438964422938740234581349603127673270057228905300657878502960921573378188452574468228189850192624310061451161411894427249307 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G016082P03AtanShifted.hi) = q11EdgeS001G016082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4467926622356553497551143072243733902154423440639874795270152627254130741117243670611024349418272960005704373567744504337451318485102420134282384195797031679241274350957499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4467926622356553497551143072243733902154423440639874795270152627254130741117243670611024349418272960005704373567744504337451318485102420134282384195797031679241274350957499749 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G016082P03AtanShifted.lo) = q11EdgeS001G016082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G016082P03AtanValue_exact : atanI q11EdgeS001G016082P03AtanArgument = q11EdgeS001G016082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G016082P03AtanArgument q11EdgeS001G016082P03AtanMagnitude q11EdgeS001G016082P03AtanPositive q11EdgeS001G016082P03AtanValue
    q11EdgeS001G016082P03AtanMagnitude_exact q11EdgeS001G016082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P03AtanArgument = N3.frac (34764500255791495239) (1939437854687500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1939437854687500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1939437854687499999 rfl
  have hInt7 : (0 : Int) * 1939437854687500000 ≤ (34764500255791495239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34764500255791495239 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G016082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G016082P03AtanPositive.lo = N3.frac (4467926622353871376842146961923951472732637553047715438964422938740234581349603127673270057228905300657878502960921573378188452574468228189850192624310061451161411894427249307) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_631508cc53c73a35
  have hBridge10 : q11EdgeS001G016082P03AtanPositive.hi = N3.frac (4467926622356553497551143072243733902154423440639874795270152627254130741117243670611024349418272960005704373567744504337451318485102420134282384195797031679241274350957499749) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2fa8597b15cb2c0e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1665832917453 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4467926622353871376842146961923951472732637553047715438964422938740234581349603127673270057228905300657878502960921573378188452574468228189850192624310061451161411894427249307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 956084204098144277209933383228358053990941430145356746696805093208294905873752137192695801714924556369099484527790465396445625627599107273569215140676122560112748749737951232 rfl
  have hInt13 : (4467926622353871376842146961923951472732637553047715438964422938740234581349603127673270057228905300657878502960921573378188452574468228189850192624310061451161411894427249307 : Int) * 1099511627776 < ((1665832917453 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1992913394555489933484949214643626022241031389134840322148692100309512031307219169301642224461482498808134329202728402575758200794589043328174455364592715839887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G016082P03AtanPositive.lo) = N3.frac (1665832917453) 1099511627776 := root129_rdn_cert (1665832917453 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1665832917455 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4467926622356553497551143072243733902154423440639874795270152627254130741117243670611024349418272960005704373567744504337451318485102420134282384195797031679241274350957499749 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 956109512084542531071501653068009721159063677366379411214724921644303265035423681760715745197603058704099381619650439896462732510476451492531648885946836665878453218101428223 rfl
  have hInt17 : (4467926622356553497551143072243733902154423440639874795270152627254130741117243670611024349418272960005704373567744504337451318485102420134282384195797031679241274350957499749 : Int) * 1099511627776 ≤ (1665832917455 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1992888086569091679623380944803974355072909141913817657630772271873503672145547624733622280978803996473134432110868428075741093911711699109212021619322001734121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G016082P03AtanPositive.hi) = N3.frac (1665832917455) 1099511627776 := root129_rup_cert (1665832917455 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G016082P03AtanValue.lo = N3.frac (1665832917453) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G016082P03AtanValue.hi = N3.frac (1665832917455) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1665832917453 : Int) * 1099511627776 = (1665832917453 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G016082P03AtanPositive.lo) = q11EdgeS001G016082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1665832917455 : Int) * 1099511627776 = (1665832917455 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G016082P03AtanPositive.hi) = q11EdgeS001G016082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G016082P03 : EV := ⟨⟨((-82829158499 : Rat) / 137438953472), ((-331316633993 : Rat) / 549755813888)⟩, ⟨((633600428065 : Rat) / 1099511627776), ((158400107017 : Rat) / 274877906944)⟩, ⟨((1665832917453 : Rat) / 1099511627776), ((1665832917455 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G016082P03AtU_exact : edge q11EdgeS001G016082P03U q11EdgeS001G016082Y = q11EdgeS001G016082P03 := by
  refine q11Edge082_exact q11EdgeS001G016082P03U q11EdgeS001G016082Y q11EdgeS001G016082P03LogArgument q11EdgeS001G016082P03AtanArgument q11EdgeS001G016082P03LogValue q11EdgeS001G016082P03AtanValue q11EdgeS001G016082P03
    q11EdgeS001G016082P03LogArgument_exact q11EdgeS001G016082P03AtanArgument_exact q11EdgeS001G016082P03LogValue_exact q11EdgeS001G016082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G016082P03U = N3.frac (34764500255791495239) (19567974063736461250) := rfl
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
  have hInt17 : 0 < (19567974063736461250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19567974063736461249 rfl
  have hInt18 : (0 : Int) * 19567974063736461250 ≤ (34764500255791495239 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34764500255791495239 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G016082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15654379250989169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15654379250989168 rfl
  have hInt22 : (0 : Int) * 15654379250989169 ≤ (1551550283750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1551550283750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G016082P03LogValue.lo = N3.frac (633600428065) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G016082P03LogValue.hi = N3.frac (158400107017) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (633600428065 : Int) * (1099511627776 : Int) = (633600428065 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P03LogValue.lo) = N3.frac (633600428065) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (158400107017 : Int) * (274877906944 : Int) = (158400107017 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P03LogValue.hi) = N3.frac (158400107017) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G016082P03AtanValue.lo = N3.frac (1665832917453) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G016082P03AtanValue.hi = N3.frac (1665832917455) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((633600428065 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-465911199711 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P03LogValue.lo) - (1 : Rat)) = N3.frac (-465911199711) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19567974063736461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21515215015097426081669447680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34764500255791495239 : Int) * (-465911199711 : Int) * (21515215015097426081669447680000 : Int) = (-16197170021529181922673034675929 : Int) * 19567974063736461250 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P03LogValue.lo) - (1 : Rat))) = N3.frac (-16197170021529181922673034675929) (21515215015097426081669447680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1551550283750000 : Int) * (1665832917453 : Int) * (1075760750754871304083472384 : Int) = (161538970984643279830546875 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G016082Y * q11EdgeS001G016082P03AtanValue.lo) = N3.frac (161538970984643279830546875) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21515215015097426081669447680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21515215015097426081669447680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-16197170021529181922673034675929 : Int) * 1075760750754871304083472384 + (161538970984643279830546875 : Int) * 21515215015097426081669447680000) * (21515215015097426081669447680000 : Int) = (-12966390601836316326062097175929 : Int) * 21515215015097426081669447680000 * 1075760750754871304083472384 := rfl
  have hBridge57 : ((q11EdgeS001G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P03AtanValue.lo)) = N3.frac (-12966390601836316326062097175929) (21515215015097426081669447680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((158400107017 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-116477799927 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P03LogValue.hi) - (1 : Rat)) = N3.frac (-116477799927) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19567974063736461250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5378803753774356520417361920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34764500255791495239 : Int) * (-116477799927 : Int) * (5378803753774356520417361920000 : Int) = (-4049292505356222105476415047553 : Int) * 19567974063736461250 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P03LogValue.hi) - (1 : Rat))) = N3.frac (-4049292505356222105476415047553) (5378803753774356520417361920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15654379250989169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (1551550283750000 : Int) * (1665832917455 : Int) * (1075760750754871304083472384 : Int) = (161538970984837223616015625 : Int) * 15654379250989169 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G016082Y * q11EdgeS001G016082P03AtanValue.hi) = N3.frac (161538970984837223616015625) (1075760750754871304083472384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5378803753774356520417361920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1075760750754871304083472384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5378803753774356520417361920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-4049292505356222105476415047553 : Int) * 1075760750754871304083472384 + (161538970984837223616015625 : Int) * 5378803753774356520417361920000) * (5378803753774356520417361920000 : Int) = (-3241597650432035987396336922553 : Int) * 5378803753774356520417361920000 * 1075760750754871304083472384 := rfl
  have hBridge77 : ((q11EdgeS001G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P03AtanValue.hi)) = N3.frac (-3241597650432035987396336922553) (5378803753774356520417361920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21515215015097426081669447680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-662633267992 : Int) * 21515215015097426081669447680000 ≤ (-12966390601836316326062097175929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78604384101165338075223556096 rfl
  have hInt80 : (-12966390601836316326062097175929 : Int) * 1099511627776 < ((-662633267992 : Int)+1) * 21515215015097426081669447680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21436610630996260743594224123903 rfl
  have hBridge81 : (rdn ((q11EdgeS001G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P03AtanValue.lo))) = N3.frac (-662633267992) 1099511627776 := root129_rdn_cert (-662633267992 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5378803753774356520417361920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-662633267986 : Int)-1) * 5378803753774356520417361920000 < (-3241597650432035987396336922553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2859828762240788446949379407871 rfl
  have hInt84 : (-3241597650432035987396336922553 : Int) * 1099511627776 ≤ (-662633267986 : Int) * 5378803753774356520417361920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2518974991533568073467982512128 rfl
  have hBridge85 : (rup ((q11EdgeS001G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P03AtanValue.hi))) = N3.frac (-662633267986) 1099511627776 := root129_rup_cert (-662633267986 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G016082P03.g.lo = N3.frac (-82829158499) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-662633267992 : Int) * 137438953472 = (-82829158499 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P03AtanValue.lo))) = q11EdgeS001G016082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G016082P03.g.hi = N3.frac (-331316633993) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-662633267986 : Int) * 549755813888 = (-331316633993 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G016082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS001G016082Y * q11EdgeS001G016082P03AtanValue.hi))) = q11EdgeS001G016082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G016082P03.l.lo = N3.frac (633600428065) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (633600428065 : Int) * 1099511627776 = (633600428065 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P03LogValue.lo) = q11EdgeS001G016082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G016082P03.l.hi = N3.frac (158400107017) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (158400107017 : Int) * 274877906944 = (158400107017 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G016082P03LogValue.hi) = q11EdgeS001G016082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G016082P03.a.lo = N3.frac (1665832917453) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1665832917453 : Int) * 1099511627776 = (1665832917453 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G016082P03AtanValue.lo = q11EdgeS001G016082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G016082P03.a.hi = N3.frac (1665832917455) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1665832917455 : Int) * 1099511627776 = (1665832917455 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G016082P03AtanValue.hi = q11EdgeS001G016082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G016082P03_exact : edge (q11EdgeS001G016082X - pinnedEdge 3) q11EdgeS001G016082Y = q11EdgeS001G016082P03 := by
  rw [q11EdgeS001G016082P03U_exact]
  exact q11EdgeS001G016082P03AtU_exact

end Li2Lean.P0.Q11Data
end
