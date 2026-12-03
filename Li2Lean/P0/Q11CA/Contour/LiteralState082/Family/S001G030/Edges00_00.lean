/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G030.Coordinates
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
def q11EdgeS001G030082P00U : Rat := ((431045516500714558311 : Rat) / 200585915790318445000)
def q11EdgeS001G030082P00LogArgument : Rat := ((186414757494569578047369235856579819172721 : Rat) / 40234709613440722488007594507218025000000)
def q11EdgeS001G030082P00AtanArgument : Rat := ((431045516500714558311 : Rat) / 24789517930000000000)
theorem q11EdgeS001G030082P00U_exact : q11EdgeS001G030082X - pinnedEdge 0 = q11EdgeS001G030082P00U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 32 - (8 : Int) * 200585915790318445000) * (200585915790318445000 : Int) = (431045516500714558311 : Int) * 200585915790318445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G030082X - pinnedEdge 0) = N3.frac (431045516500714558311) (200585915790318445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082P00U = N3.frac (431045516500714558311) (200585915790318445000) := rfl
  have hInt9 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (431045516500714558311 : Int) * 200585915790318445000 = (431045516500714558311 : Int) * 200585915790318445000 := rfl
  have hBridge12 : (q11EdgeS001G030082X - pinnedEdge 0) = q11EdgeS001G030082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082P00LogArgument_exact : q11EdgeS001G030082P00U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082P00LogArgument := by
  have hBridge1 : q11EdgeS001G030082P00U = N3.frac (431045516500714558311) (200585915790318445000) := rfl
  have hInt2 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (431045516500714558311 : Int) * (431045516500714558311 : Int) * (40234709613440722488007594507218025000000 : Int) = (185800237295367786562469235856579819172721 : Int) * 200585915790318445000 * 200585915790318445000 := rfl
  have hBridge6 : (q11EdgeS001G030082P00U * q11EdgeS001G030082P00U) = N3.frac (185800237295367786562469235856579819172721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00U ^ 2) = (q11EdgeS001G030082P00U * q11EdgeS001G030082P00U) := pow_two q11EdgeS001G030082P00U
  have hBridge8 : (q11EdgeS001G030082P00U ^ 2) = N3.frac (185800237295367786562469235856579819172721) (40234709613440722488007594507218025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt10 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957903586000000 : Int) * (4957903586000000 : Int) * (1609388384537628899520303780288721 : Int) = (24580807968071659396000000000000 : Int) * 40117183158063689 * 40117183158063689 := rfl
  have hBridge14 : (q11EdgeS001G030082Y * q11EdgeS001G030082Y) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G030082Y ^ 2) = (q11EdgeS001G030082Y * q11EdgeS001G030082Y) := pow_two q11EdgeS001G030082Y
  have hBridge16 : (q11EdgeS001G030082Y ^ 2) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := hBridge15.trans hBridge14
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((185800237295367786562469235856579819172721 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 40234709613440722488007594507218025000000) * (40234709613440722488007594507218025000000 : Int) = (186414757494569578047369235856579819172721 : Int) * 40234709613440722488007594507218025000000 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082P00U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (186414757494569578047369235856579819172721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082P00LogArgument = N3.frac (186414757494569578047369235856579819172721) (40234709613440722488007594507218025000000) := rfl
  have hInt23 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186414757494569578047369235856579819172721 : Int) * 40234709613440722488007594507218025000000 = (186414757494569578047369235856579819172721 : Int) * 40234709613440722488007594507218025000000 := rfl
  have hBridge26 : ((q11EdgeS001G030082P00U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082P00AtanArgument_exact : q11EdgeS001G030082P00U / q11EdgeS001G030082Y = q11EdgeS001G030082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G030082P00U = N3.frac (431045516500714558311) (200585915790318445000) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (431045516500714558311 : Int) * 40117183158063689 * (24789517930000000000 : Int) = (431045516500714558311 : Int) * 200585915790318445000 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082P00U / q11EdgeS001G030082Y) = N3.frac (431045516500714558311) (24789517930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082P00AtanArgument = N3.frac (431045516500714558311) (24789517930000000000) := rfl
  have hInt10 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (431045516500714558311 : Int) * 24789517930000000000 = (431045516500714558311 : Int) * 24789517930000000000 := rfl
  have hBridge13 : (q11EdgeS001G030082P00U / q11EdgeS001G030082Y) = q11EdgeS001G030082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082P00LogK : Int := 2
def q11EdgeS001G030082P00LogDown : Rat := ((159194942799 : Rat) / 137438953472)
def q11EdgeS001G030082P00LogUp : Rat := ((1273559542393 : Rat) / 1099511627776)
def q11EdgeS001G030082P00LogY : Rat := ((21755989327 : Rat) / 296633896271)
theorem q11EdgeS001G030082P00LogK_exact : logRed q11EdgeS001G030082P00LogArgument = q11EdgeS001G030082P00LogK := by
  have hBridge1 : q11EdgeS001G030082P00LogArgument = N3.frac (186414757494569578047369235856579819172721) (40234709613440722488007594507218025000000) := rfl
  have hInt2 : (40234709613440722488007594507218025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2149645790623341777643687456581986262319 : Int) * 186414757494569578047369235856579819172721 + (9959701526574631057986072699014058504299 : Int) * 40234709613440722488007594507218025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082P00LogArgument.num = (186414757494569578047369235856579819172721 : Int) ∧ q11EdgeS001G030082P00LogArgument.den = (40234709613440722488007594507218025000000 : Nat) := N3.canonical hInt2 (-2149645790623341777643687456581986262319) (9959701526574631057986072699014058504299) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 186414757494569578047369235856579819172721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (186414757494569578047369235856579819172721 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 186414757494569578047369235856579819172721 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40234709613440722488007594507218025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40234709613440722488007594507218025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40234709613440722488007594507218025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (321877676907525779904060756057744200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (186414757494569578047369235856579819172721 : Int) * 1 * (321877676907525779904060756057744200000000 : Int) = (186414757494569578047369235856579819172721 : Int) * 40234709613440722488007594507218025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082P00LogArgument / pow2z (3 : Int)) = N3.frac (186414757494569578047369235856579819172721) (321877676907525779904060756057744200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (321877676907525779904060756057744200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321877676907525779904060756057744199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (186414757494569578047369235856579819172721 : Int) * 3 ≤ (4 : Int) * 321877676907525779904060756057744200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 728266435146394385474135316661237342481837 rfl
  have hBridge42 : (q11EdgeS001G030082P00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (321877676907525779904060756057744200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321877676907525779904060756057744199999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (186414757494569578047369235856579819172721 : Int) * 3 < (2 : Int) * 321877676907525779904060756057744200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 84511081331342825666013804545748942481836 rfl
  have hBridge46 : (q11EdgeS001G030082P00LogArgument / pow2z (3 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G030082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082P00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 186414757494569578047369235856579819172721 : Int) - (Nat.log2 40234709613440722488007594507218025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G030082P00LogArgument 3 he hBridge42 hBridge46
theorem q11EdgeS001G030082P00LogDown_exact : rdn (q11EdgeS001G030082P00LogArgument / pow2z q11EdgeS001G030082P00LogK) = q11EdgeS001G030082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G030082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P00LogArgument = N3.frac (186414757494569578047369235856579819172721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160938838453762889952030378028872100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186414757494569578047369235856579819172721 : Int) * 1 * (160938838453762889952030378028872100000000 : Int) = (186414757494569578047369235856579819172721 : Int) * 40234709613440722488007594507218025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P00LogArgument / pow2z q11EdgeS001G030082P00LogK) = N3.frac (186414757494569578047369235856579819172721) (160938838453762889952030378028872100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160938838453762889952030378028872100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1273559542392 : Int) * 160938838453762889952030378028872100000000 ≤ (186414757494569578047369235856579819172721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48213261573161077440220018774137205098496 rfl
  have hInt18 : (186414757494569578047369235856579819172721 : Int) * 1099511627776 < ((1273559542392 : Int)+1) * 160938838453762889952030378028872100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112725576880601812511810359254734894901503 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082P00LogArgument / pow2z q11EdgeS001G030082P00LogK)) = N3.frac (1273559542392) 1099511627776 := root129_rdn_cert (1273559542392 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P00LogDown = N3.frac (159194942799) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273559542392 : Int) * 137438953472 = (159194942799 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082P00LogArgument / pow2z q11EdgeS001G030082P00LogK)) = q11EdgeS001G030082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P00LogUp_exact : rup (q11EdgeS001G030082P00LogArgument / pow2z q11EdgeS001G030082P00LogK) = q11EdgeS001G030082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G030082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P00LogArgument = N3.frac (186414757494569578047369235856579819172721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160938838453762889952030378028872100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (186414757494569578047369235856579819172721 : Int) * 1 * (160938838453762889952030378028872100000000 : Int) = (186414757494569578047369235856579819172721 : Int) * 40234709613440722488007594507218025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P00LogArgument / pow2z q11EdgeS001G030082P00LogK) = N3.frac (186414757494569578047369235856579819172721) (160938838453762889952030378028872100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160938838453762889952030378028872100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1273559542393 : Int)-1) * 160938838453762889952030378028872100000000 < (186414757494569578047369235856579819172721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48213261573161077440220018774137205098495 rfl
  have hInt18 : (186414757494569578047369235856579819172721 : Int) * 1099511627776 ≤ (1273559542393 : Int) * 160938838453762889952030378028872100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112725576880601812511810359254734894901504 rfl
  have hBridge19 : (rup (q11EdgeS001G030082P00LogArgument / pow2z q11EdgeS001G030082P00LogK)) = N3.frac (1273559542393) 1099511627776 := root129_rup_cert (1273559542393 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P00LogUp = N3.frac (1273559542393) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1273559542393 : Int) * 1099511627776 = (1273559542393 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082P00LogArgument / pow2z q11EdgeS001G030082P00LogK)) = q11EdgeS001G030082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P00LogY_exact : logCoordinate q11EdgeS001G030082P00LogDown = q11EdgeS001G030082P00LogY := by
  have hBridge1 : q11EdgeS001G030082P00LogDown = N3.frac (159194942799) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((159194942799 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (21755989327 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082P00LogDown - (1 : Rat)) = N3.frac (21755989327) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((159194942799 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (296633896271 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082P00LogDown + (1 : Rat)) = N3.frac (296633896271) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21755989327 : Int) * 137438953472 * (296633896271 : Int) = (21755989327 : Int) * 137438953472 * (296633896271 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082P00LogDown - (1 : Rat)) / (q11EdgeS001G030082P00LogDown + (1 : Rat))) = N3.frac (21755989327) (296633896271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082P00LogDown = ((q11EdgeS001G030082P00LogDown - (1 : Rat)) / (q11EdgeS001G030082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082P00LogDown = N3.frac (21755989327) (296633896271) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hInt23 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21755989327 : Int) * 296633896271 = (21755989327 : Int) * 296633896271 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082P00LogDown = q11EdgeS001G030082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082P00LogH0 : Rat := ((18310134673999604246029570290394968640729420940661244458253755876264173586373037383855727775582709080658237334027824108 : Rat) / 18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465)
def q11EdgeS001G030082P00LogH1 : Rat := ((69462916992140591927848652712953554923513772352658433699046565801435773632301861453383786221667 : Rat) / 207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865)
def q11EdgeS001G030082P00LogH2 : Rat := ((473947631378518392072377351890172826493056916792360895787544916466111328 : Rat) / 2360629860389295846525882624411156474115874347672530312659652579266084265)
def q11EdgeS001G030082P00LogH3 : Rat := ((769731885037715182966143274877357189108328158255 : Rat) / 5365575861579000801392619950436290144287836105333)
def q11EdgeS001G030082P00LogH4 : Rat := ((972168260230427105976212 : Rat) / 8711175173274524382838659)
def q11EdgeS001G030082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P00LogP1 : Rat := ((473323071596537912929 : Rat) / 87991668416914387705441)
def q11EdgeS001G030082P00LogP2 : Rat := ((224034730105581355186827251479687185359041 : Rat) / 7742533710792208948618499206978773656981004481)
def q11EdgeS001G030082P00LogP3 : Rat := ((106040806597875131598166158854220210164441544326779683660941089 : Rat) / 681278458986809768117137842542902301332142668880961129194704929081121)
def q11EdgeS001G030082P00LogP4 : Rat := ((50191560293480680815777308246874611871952084896001698152323951850260958308080439681 : Rat) / 59946828262753773080712371097554072503852326390894549748103525104761853193803874863742079361)
def q11EdgeS001G030082P00LogP5 : Rat := ((23756823486333105747017532850350122039593500441079461907624075709248814705635757817954968834552414535649 : Rat) / 5274821435141941966714594873496357715090991741542021701418421582038497855736727872830979450694700978649742913503201)
def q11EdgeS001G030082P00LogP6 : Rat := ((11244652663927958041505888197175597701923737508831136921819128970458575196289451244673703251275791989947560527032697128505921 : Rat) / 464140338679442239298155983933549915853712180786532935638563598463469861994161337572602064276265297506360224069904586899702358097398616641)
theorem q11EdgeS001G030082P00LogH6_exact : hsum (q11EdgeS001G030082P00LogY ^ 2) 6 0 = q11EdgeS001G030082P00LogH6 := by
  have hBridge1 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hInt2 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21755989327 : Int) * (21755989327 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 296633896271 * 296633896271 := rfl
  have hBridge6 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00LogY ^ 2) = (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) := pow_two q11EdgeS001G030082P00LogY
  have hBridge8 : (q11EdgeS001G030082P00LogY ^ 2) = N3.frac (473323071596537912929) (87991668416914387705441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082P00LogH5_exact : hsum (q11EdgeS001G030082P00LogY ^ 2) 5 1 = q11EdgeS001G030082P00LogH5 := by
  have hBridge1 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hInt2 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21755989327 : Int) * (21755989327 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 296633896271 * 296633896271 := rfl
  have hBridge6 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00LogY ^ 2) = (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) := pow_two q11EdgeS001G030082P00LogY
  have hBridge8 : (q11EdgeS001G030082P00LogY ^ 2) = N3.frac (473323071596537912929) (87991668416914387705441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (473323071596537912929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 87991668416914387705441 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH6)) = q11EdgeS001G030082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P00LogY ^ 2) 5 0 q11EdgeS001G030082P00LogH6 q11EdgeS001G030082P00LogH5 q11EdgeS001G030082P00LogH6_exact hBridge32
theorem q11EdgeS001G030082P00LogH4_exact : hsum (q11EdgeS001G030082P00LogY ^ 2) 4 2 = q11EdgeS001G030082P00LogH4 := by
  have hBridge1 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hInt2 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21755989327 : Int) * (21755989327 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 296633896271 * 296633896271 := rfl
  have hBridge6 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00LogY ^ 2) = (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) := pow_two q11EdgeS001G030082P00LogY
  have hBridge8 : (q11EdgeS001G030082P00LogY ^ 2) = N3.frac (473323071596537912929) (87991668416914387705441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P00LogH4 = N3.frac (972168260230427105976212) (8711175173274524382838659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (967908352586058264759851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (473323071596537912929 : Int) * (1 : Int) * (967908352586058264759851 : Int) = (473323071596537912929 : Int) * 87991668416914387705441 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH5) = N3.frac (473323071596537912929) (967908352586058264759851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (967908352586058264759851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8711175173274524382838659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 967908352586058264759851 + (473323071596537912929 : Int) * 9) * (8711175173274524382838659 : Int) = (972168260230427105976212 : Int) * 9 * 967908352586058264759851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH5)) = N3.frac (972168260230427105976212) (8711175173274524382838659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8711175173274524382838659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8711175173274524382838659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (972168260230427105976212 : Int) * 8711175173274524382838659 = (972168260230427105976212 : Int) * 8711175173274524382838659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH5)) = q11EdgeS001G030082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P00LogY ^ 2) 4 1 q11EdgeS001G030082P00LogH5 q11EdgeS001G030082P00LogH4 q11EdgeS001G030082P00LogH5_exact hBridge32
theorem q11EdgeS001G030082P00LogH3_exact : hsum (q11EdgeS001G030082P00LogY ^ 2) 3 3 = q11EdgeS001G030082P00LogH3 := by
  have hBridge1 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hInt2 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21755989327 : Int) * (21755989327 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 296633896271 * 296633896271 := rfl
  have hBridge6 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00LogY ^ 2) = (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) := pow_two q11EdgeS001G030082P00LogY
  have hBridge8 : (q11EdgeS001G030082P00LogY ^ 2) = N3.frac (473323071596537912929) (87991668416914387705441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P00LogH3 = N3.frac (769731885037715182966143274877357189108328158255) (5365575861579000801392619950436290144287836105333) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P00LogH4 = N3.frac (972168260230427105976212) (8711175173274524382838659) := rfl
  have hInt19 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8711175173274524382838659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (766510837368428685913231421490898592041119443619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (473323071596537912929 : Int) * (972168260230427105976212 : Int) * (766510837368428685913231421490898592041119443619 : Int) = (460149667040928150415979055208371009601244948 : Int) * 87991668416914387705441 * 8711175173274524382838659 := rfl
  have hBridge23 : ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH4) = N3.frac (460149667040928150415979055208371009601244948) (766510837368428685913231421490898592041119443619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (766510837368428685913231421490898592041119443619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5365575861579000801392619950436290144287836105333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 766510837368428685913231421490898592041119443619 + (460149667040928150415979055208371009601244948 : Int) * 7) * (5365575861579000801392619950436290144287836105333 : Int) = (769731885037715182966143274877357189108328158255 : Int) * 7 * 766510837368428685913231421490898592041119443619 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH4)) = N3.frac (769731885037715182966143274877357189108328158255) (5365575861579000801392619950436290144287836105333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5365575861579000801392619950436290144287836105333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5365575861579000801392619950436290144287836105333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (769731885037715182966143274877357189108328158255 : Int) * 5365575861579000801392619950436290144287836105333 = (769731885037715182966143274877357189108328158255 : Int) * 5365575861579000801392619950436290144287836105333 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH4)) = q11EdgeS001G030082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P00LogY ^ 2) 3 2 q11EdgeS001G030082P00LogH4 q11EdgeS001G030082P00LogH3 q11EdgeS001G030082P00LogH4_exact hBridge32
theorem q11EdgeS001G030082P00LogH2_exact : hsum (q11EdgeS001G030082P00LogY ^ 2) 2 4 = q11EdgeS001G030082P00LogH2 := by
  have hBridge1 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hInt2 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21755989327 : Int) * (21755989327 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 296633896271 * 296633896271 := rfl
  have hBridge6 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00LogY ^ 2) = (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) := pow_two q11EdgeS001G030082P00LogY
  have hBridge8 : (q11EdgeS001G030082P00LogY ^ 2) = N3.frac (473323071596537912929) (87991668416914387705441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P00LogH2 = N3.frac (473947631378518392072377351890172826493056916792360895787544916466111328) (2360629860389295846525882624411156474115874347672530312659652579266084265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P00LogH3 = N3.frac (769731885037715182966143274877357189108328158255) (5365575861579000801392619950436290144287836105333) := rfl
  have hInt19 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5365575861579000801392619950436290144287836105333 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (472125972077859169305176524882231294823174869534506062531930515853216853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (473323071596537912929 : Int) * (769731885037715182966143274877357189108328158255 : Int) * (472125972077859169305176524882231294823174869534506062531930515853216853 : Int) = (364331860131844553440165401588306333976409451570966651122880122578895 : Int) * 87991668416914387705441 * 5365575861579000801392619950436290144287836105333 := rfl
  have hBridge23 : ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH3) = N3.frac (364331860131844553440165401588306333976409451570966651122880122578895) (472125972077859169305176524882231294823174869534506062531930515853216853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (472125972077859169305176524882231294823174869534506062531930515853216853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2360629860389295846525882624411156474115874347672530312659652579266084265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 472125972077859169305176524882231294823174869534506062531930515853216853 + (364331860131844553440165401588306333976409451570966651122880122578895 : Int) * 5) * (2360629860389295846525882624411156474115874347672530312659652579266084265 : Int) = (473947631378518392072377351890172826493056916792360895787544916466111328 : Int) * 5 * 472125972077859169305176524882231294823174869534506062531930515853216853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH3)) = N3.frac (473947631378518392072377351890172826493056916792360895787544916466111328) (2360629860389295846525882624411156474115874347672530312659652579266084265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2360629860389295846525882624411156474115874347672530312659652579266084265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2360629860389295846525882624411156474115874347672530312659652579266084265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (473947631378518392072377351890172826493056916792360895787544916466111328 : Int) * 2360629860389295846525882624411156474115874347672530312659652579266084265 = (473947631378518392072377351890172826493056916792360895787544916466111328 : Int) * 2360629860389295846525882624411156474115874347672530312659652579266084265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH3)) = q11EdgeS001G030082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P00LogY ^ 2) 2 3 q11EdgeS001G030082P00LogH3 q11EdgeS001G030082P00LogH2 q11EdgeS001G030082P00LogH3_exact hBridge32
theorem q11EdgeS001G030082P00LogH1_exact : hsum (q11EdgeS001G030082P00LogY ^ 2) 1 5 = q11EdgeS001G030082P00LogH1 := by
  have hBridge1 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hInt2 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21755989327 : Int) * (21755989327 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 296633896271 * 296633896271 := rfl
  have hBridge6 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00LogY ^ 2) = (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) := pow_two q11EdgeS001G030082P00LogY
  have hBridge8 : (q11EdgeS001G030082P00LogY ^ 2) = N3.frac (473323071596537912929) (87991668416914387705441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P00LogH1 = N3.frac (69462916992140591927848652712953554923513772352658433699046565801435773632301861453383786221667) (207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P00LogH2 = N3.frac (473947631378518392072377351890172826493056916792360895787544916466111328) (2360629860389295846525882624411156474115874347672530312659652579266084265) := rfl
  have hInt19 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2360629860389295846525882624411156474115874347672530312659652579266084265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (473323071596537912929 : Int) * (473947631378518392072377351890172826493056916792360895787544916466111328 : Int) * (207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865 : Int) = (224330348659984019625864095278601181564335371175228739986994305435833193458385985761684559712 : Int) * 87991668416914387705441 * 2360629860389295846525882624411156474115874347672530312659652579266084265 := rfl
  have hBridge23 : ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH2) = N3.frac (224330348659984019625864095278601181564335371175228739986994305435833193458385985761684559712) (207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865 + (224330348659984019625864095278601181564335371175228739986994305435833193458385985761684559712 : Int) * 3) * (207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865 : Int) = (69462916992140591927848652712953554923513772352658433699046565801435773632301861453383786221667 : Int) * 3 * 207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH2)) = N3.frac (69462916992140591927848652712953554923513772352658433699046565801435773632301861453383786221667) (207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69462916992140591927848652712953554923513772352658433699046565801435773632301861453383786221667 : Int) * 207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865 = (69462916992140591927848652712953554923513772352658433699046565801435773632301861453383786221667 : Int) * 207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH2)) = q11EdgeS001G030082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P00LogY ^ 2) 1 4 q11EdgeS001G030082P00LogH2 q11EdgeS001G030082P00LogH1 q11EdgeS001G030082P00LogH2_exact hBridge32
theorem q11EdgeS001G030082P00LogH0_exact : hsum (q11EdgeS001G030082P00LogY ^ 2) 0 6 = q11EdgeS001G030082P00LogH0 := by
  have hBridge1 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hInt2 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21755989327 : Int) * (21755989327 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 296633896271 * 296633896271 := rfl
  have hBridge6 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00LogY ^ 2) = (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) := pow_two q11EdgeS001G030082P00LogY
  have hBridge8 : (q11EdgeS001G030082P00LogY ^ 2) = N3.frac (473323071596537912929) (87991668416914387705441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P00LogH0 = N3.frac (18310134673999604246029570290394968640729420940661244458253755876264173586373037383855727775582709080658237334027824108) (18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P00LogH1 = N3.frac (69462916992140591927848652712953554923513772352658433699046565801435773632301861453383786221667) (207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865) := rfl
  have hInt19 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (473323071596537912929 : Int) * (69462916992140591927848652712953554923513772352658433699046565801435773632301861453383786221667 : Int) * (18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465 : Int) = (32878401232775331363499053730089157939134556218139262838925094500778516245275304496383978925570189636878138739232643 : Int) * 87991668416914387705441 * 207715759930441823724668365853024861225848310944449614877178714487999821316530426402866304985865 := rfl
  have hBridge23 : ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH1) = N3.frac (32878401232775331363499053730089157939134556218139262838925094500778516245275304496383978925570189636878138739232643) (18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465 + (32878401232775331363499053730089157939134556218139262838925094500778516245275304496383978925570189636878138739232643 : Int) * 1) * (18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465 : Int) = (18310134673999604246029570290394968640729420940661244458253755876264173586373037383855727775582709080658237334027824108 : Int) * 1 * 18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH1)) = N3.frac (18310134673999604246029570290394968640729420940661244458253755876264173586373037383855727775582709080658237334027824108) (18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18310134673999604246029570290394968640729420940661244458253755876264173586373037383855727775582709080658237334027824108 : Int) * 18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465 = (18310134673999604246029570290394968640729420940661244458253755876264173586373037383855727775582709080658237334027824108 : Int) * 18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P00LogY ^ 2) * q11EdgeS001G030082P00LogH1)) = q11EdgeS001G030082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P00LogY ^ 2) 0 5 q11EdgeS001G030082P00LogH1 q11EdgeS001G030082P00LogH0 q11EdgeS001G030082P00LogH1_exact hBridge32
theorem q11EdgeS001G030082P00LogP0_exact : (q11EdgeS001G030082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P00LogP0 := by
  have hBridge1 : q11EdgeS001G030082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082P00LogP1_exact : (q11EdgeS001G030082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P00LogP1 := by
  have hBridge1 : q11EdgeS001G030082P00LogP1 = N3.frac (473323071596537912929) (87991668416914387705441) := rfl
  have hBridge2 : q11EdgeS001G030082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hInt4 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21755989327 : Int) * (21755989327 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 296633896271 * 296633896271 := rfl
  have hBridge8 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P00LogY ^ 2) = (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) := pow_two q11EdgeS001G030082P00LogY
  have hBridge10 : (q11EdgeS001G030082P00LogY ^ 2) = N3.frac (473323071596537912929) (87991668416914387705441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (473323071596537912929 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 1 * 87991668416914387705441 := rfl
  have hBridge15 : (q11EdgeS001G030082P00LogP0 * (q11EdgeS001G030082P00LogY ^ 2)) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (473323071596537912929 : Int) * 87991668416914387705441 = (473323071596537912929 : Int) * 87991668416914387705441 := rfl
  have hBridge19 : (q11EdgeS001G030082P00LogP0 * (q11EdgeS001G030082P00LogY ^ 2)) = q11EdgeS001G030082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P00LogY ^ 2) 0 q11EdgeS001G030082P00LogP0 q11EdgeS001G030082P00LogP1 q11EdgeS001G030082P00LogP0_exact hBridge19
theorem q11EdgeS001G030082P00LogP2_exact : (q11EdgeS001G030082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P00LogP2 := by
  have hBridge1 : q11EdgeS001G030082P00LogP2 = N3.frac (224034730105581355186827251479687185359041) (7742533710792208948618499206978773656981004481) := rfl
  have hBridge2 : q11EdgeS001G030082P00LogP1 = N3.frac (473323071596537912929) (87991668416914387705441) := rfl
  have hBridge3 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hInt4 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21755989327 : Int) * (21755989327 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 296633896271 * 296633896271 := rfl
  have hBridge8 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P00LogY ^ 2) = (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) := pow_two q11EdgeS001G030082P00LogY
  have hBridge10 : (q11EdgeS001G030082P00LogY ^ 2) = N3.frac (473323071596537912929) (87991668416914387705441) := hBridge9.trans hBridge8
  have hInt11 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7742533710792208948618499206978773656981004481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (473323071596537912929 : Int) * (473323071596537912929 : Int) * (7742533710792208948618499206978773656981004481 : Int) = (224034730105581355186827251479687185359041 : Int) * 87991668416914387705441 * 87991668416914387705441 := rfl
  have hBridge15 : (q11EdgeS001G030082P00LogP1 * (q11EdgeS001G030082P00LogY ^ 2)) = N3.frac (224034730105581355186827251479687185359041) (7742533710792208948618499206978773656981004481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7742533710792208948618499206978773656981004481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7742533710792208948618499206978773656981004481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (224034730105581355186827251479687185359041 : Int) * 7742533710792208948618499206978773656981004481 = (224034730105581355186827251479687185359041 : Int) * 7742533710792208948618499206978773656981004481 := rfl
  have hBridge19 : (q11EdgeS001G030082P00LogP1 * (q11EdgeS001G030082P00LogY ^ 2)) = q11EdgeS001G030082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P00LogY ^ 2) 1 q11EdgeS001G030082P00LogP1 q11EdgeS001G030082P00LogP2 q11EdgeS001G030082P00LogP1_exact hBridge19
theorem q11EdgeS001G030082P00LogP3_exact : (q11EdgeS001G030082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P00LogP3 := by
  have hBridge1 : q11EdgeS001G030082P00LogP3 = N3.frac (106040806597875131598166158854220210164441544326779683660941089) (681278458986809768117137842542902301332142668880961129194704929081121) := rfl
  have hBridge2 : q11EdgeS001G030082P00LogP2 = N3.frac (224034730105581355186827251479687185359041) (7742533710792208948618499206978773656981004481) := rfl
  have hBridge3 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hInt4 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21755989327 : Int) * (21755989327 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 296633896271 * 296633896271 := rfl
  have hBridge8 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P00LogY ^ 2) = (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) := pow_two q11EdgeS001G030082P00LogY
  have hBridge10 : (q11EdgeS001G030082P00LogY ^ 2) = N3.frac (473323071596537912929) (87991668416914387705441) := hBridge9.trans hBridge8
  have hInt11 : (7742533710792208948618499206978773656981004481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681278458986809768117137842542902301332142668880961129194704929081121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (224034730105581355186827251479687185359041 : Int) * (473323071596537912929 : Int) * (681278458986809768117137842542902301332142668880961129194704929081121 : Int) = (106040806597875131598166158854220210164441544326779683660941089 : Int) * 7742533710792208948618499206978773656981004481 * 87991668416914387705441 := rfl
  have hBridge15 : (q11EdgeS001G030082P00LogP2 * (q11EdgeS001G030082P00LogY ^ 2)) = N3.frac (106040806597875131598166158854220210164441544326779683660941089) (681278458986809768117137842542902301332142668880961129194704929081121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681278458986809768117137842542902301332142668880961129194704929081121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681278458986809768117137842542902301332142668880961129194704929081121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106040806597875131598166158854220210164441544326779683660941089 : Int) * 681278458986809768117137842542902301332142668880961129194704929081121 = (106040806597875131598166158854220210164441544326779683660941089 : Int) * 681278458986809768117137842542902301332142668880961129194704929081121 := rfl
  have hBridge19 : (q11EdgeS001G030082P00LogP2 * (q11EdgeS001G030082P00LogY ^ 2)) = q11EdgeS001G030082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P00LogY ^ 2) 2 q11EdgeS001G030082P00LogP2 q11EdgeS001G030082P00LogP3 q11EdgeS001G030082P00LogP2_exact hBridge19
theorem q11EdgeS001G030082P00LogP4_exact : (q11EdgeS001G030082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P00LogP4 := by
  have hBridge1 : q11EdgeS001G030082P00LogP4 = N3.frac (50191560293480680815777308246874611871952084896001698152323951850260958308080439681) (59946828262753773080712371097554072503852326390894549748103525104761853193803874863742079361) := rfl
  have hBridge2 : q11EdgeS001G030082P00LogP3 = N3.frac (106040806597875131598166158854220210164441544326779683660941089) (681278458986809768117137842542902301332142668880961129194704929081121) := rfl
  have hBridge3 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hInt4 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21755989327 : Int) * (21755989327 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 296633896271 * 296633896271 := rfl
  have hBridge8 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P00LogY ^ 2) = (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) := pow_two q11EdgeS001G030082P00LogY
  have hBridge10 : (q11EdgeS001G030082P00LogY ^ 2) = N3.frac (473323071596537912929) (87991668416914387705441) := hBridge9.trans hBridge8
  have hInt11 : (681278458986809768117137842542902301332142668880961129194704929081121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59946828262753773080712371097554072503852326390894549748103525104761853193803874863742079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106040806597875131598166158854220210164441544326779683660941089 : Int) * (473323071596537912929 : Int) * (59946828262753773080712371097554072503852326390894549748103525104761853193803874863742079361 : Int) = (50191560293480680815777308246874611871952084896001698152323951850260958308080439681 : Int) * 681278458986809768117137842542902301332142668880961129194704929081121 * 87991668416914387705441 := rfl
  have hBridge15 : (q11EdgeS001G030082P00LogP3 * (q11EdgeS001G030082P00LogY ^ 2)) = N3.frac (50191560293480680815777308246874611871952084896001698152323951850260958308080439681) (59946828262753773080712371097554072503852326390894549748103525104761853193803874863742079361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59946828262753773080712371097554072503852326390894549748103525104761853193803874863742079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59946828262753773080712371097554072503852326390894549748103525104761853193803874863742079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50191560293480680815777308246874611871952084896001698152323951850260958308080439681 : Int) * 59946828262753773080712371097554072503852326390894549748103525104761853193803874863742079361 = (50191560293480680815777308246874611871952084896001698152323951850260958308080439681 : Int) * 59946828262753773080712371097554072503852326390894549748103525104761853193803874863742079361 := rfl
  have hBridge19 : (q11EdgeS001G030082P00LogP3 * (q11EdgeS001G030082P00LogY ^ 2)) = q11EdgeS001G030082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P00LogY ^ 2) 3 q11EdgeS001G030082P00LogP3 q11EdgeS001G030082P00LogP4 q11EdgeS001G030082P00LogP3_exact hBridge19
theorem q11EdgeS001G030082P00LogP5_exact : (q11EdgeS001G030082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P00LogP5 := by
  have hBridge1 : q11EdgeS001G030082P00LogP5 = N3.frac (23756823486333105747017532850350122039593500441079461907624075709248814705635757817954968834552414535649) (5274821435141941966714594873496357715090991741542021701418421582038497855736727872830979450694700978649742913503201) := rfl
  have hBridge2 : q11EdgeS001G030082P00LogP4 = N3.frac (50191560293480680815777308246874611871952084896001698152323951850260958308080439681) (59946828262753773080712371097554072503852326390894549748103525104761853193803874863742079361) := rfl
  have hBridge3 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hInt4 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21755989327 : Int) * (21755989327 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 296633896271 * 296633896271 := rfl
  have hBridge8 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P00LogY ^ 2) = (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) := pow_two q11EdgeS001G030082P00LogY
  have hBridge10 : (q11EdgeS001G030082P00LogY ^ 2) = N3.frac (473323071596537912929) (87991668416914387705441) := hBridge9.trans hBridge8
  have hInt11 : (59946828262753773080712371097554072503852326390894549748103525104761853193803874863742079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5274821435141941966714594873496357715090991741542021701418421582038497855736727872830979450694700978649742913503201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50191560293480680815777308246874611871952084896001698152323951850260958308080439681 : Int) * (473323071596537912929 : Int) * (5274821435141941966714594873496357715090991741542021701418421582038497855736727872830979450694700978649742913503201 : Int) = (23756823486333105747017532850350122039593500441079461907624075709248814705635757817954968834552414535649 : Int) * 59946828262753773080712371097554072503852326390894549748103525104761853193803874863742079361 * 87991668416914387705441 := rfl
  have hBridge15 : (q11EdgeS001G030082P00LogP4 * (q11EdgeS001G030082P00LogY ^ 2)) = N3.frac (23756823486333105747017532850350122039593500441079461907624075709248814705635757817954968834552414535649) (5274821435141941966714594873496357715090991741542021701418421582038497855736727872830979450694700978649742913503201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5274821435141941966714594873496357715090991741542021701418421582038497855736727872830979450694700978649742913503201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5274821435141941966714594873496357715090991741542021701418421582038497855736727872830979450694700978649742913503201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23756823486333105747017532850350122039593500441079461907624075709248814705635757817954968834552414535649 : Int) * 5274821435141941966714594873496357715090991741542021701418421582038497855736727872830979450694700978649742913503201 = (23756823486333105747017532850350122039593500441079461907624075709248814705635757817954968834552414535649 : Int) * 5274821435141941966714594873496357715090991741542021701418421582038497855736727872830979450694700978649742913503201 := rfl
  have hBridge19 : (q11EdgeS001G030082P00LogP4 * (q11EdgeS001G030082P00LogY ^ 2)) = q11EdgeS001G030082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P00LogY ^ 2) 4 q11EdgeS001G030082P00LogP4 q11EdgeS001G030082P00LogP5 q11EdgeS001G030082P00LogP4_exact hBridge19
theorem q11EdgeS001G030082P00LogP6_exact : (q11EdgeS001G030082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P00LogP6 := by
  have hBridge1 : q11EdgeS001G030082P00LogP6 = N3.frac (11244652663927958041505888197175597701923737508831136921819128970458575196289451244673703251275791989947560527032697128505921) (464140338679442239298155983933549915853712180786532935638563598463469861994161337572602064276265297506360224069904586899702358097398616641) := rfl
  have hBridge2 : q11EdgeS001G030082P00LogP5 = N3.frac (23756823486333105747017532850350122039593500441079461907624075709248814705635757817954968834552414535649) (5274821435141941966714594873496357715090991741542021701418421582038497855736727872830979450694700978649742913503201) := rfl
  have hBridge3 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hInt4 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21755989327 : Int) * (21755989327 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 296633896271 * 296633896271 := rfl
  have hBridge8 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P00LogY ^ 2) = (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) := pow_two q11EdgeS001G030082P00LogY
  have hBridge10 : (q11EdgeS001G030082P00LogY ^ 2) = N3.frac (473323071596537912929) (87991668416914387705441) := hBridge9.trans hBridge8
  have hInt11 : (5274821435141941966714594873496357715090991741542021701418421582038497855736727872830979450694700978649742913503201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (464140338679442239298155983933549915853712180786532935638563598463469861994161337572602064276265297506360224069904586899702358097398616641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23756823486333105747017532850350122039593500441079461907624075709248814705635757817954968834552414535649 : Int) * (473323071596537912929 : Int) * (464140338679442239298155983933549915853712180786532935638563598463469861994161337572602064276265297506360224069904586899702358097398616641 : Int) = (11244652663927958041505888197175597701923737508831136921819128970458575196289451244673703251275791989947560527032697128505921 : Int) * 5274821435141941966714594873496357715090991741542021701418421582038497855736727872830979450694700978649742913503201 * 87991668416914387705441 := rfl
  have hBridge15 : (q11EdgeS001G030082P00LogP5 * (q11EdgeS001G030082P00LogY ^ 2)) = N3.frac (11244652663927958041505888197175597701923737508831136921819128970458575196289451244673703251275791989947560527032697128505921) (464140338679442239298155983933549915853712180786532935638563598463469861994161337572602064276265297506360224069904586899702358097398616641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (464140338679442239298155983933549915853712180786532935638563598463469861994161337572602064276265297506360224069904586899702358097398616641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (464140338679442239298155983933549915853712180786532935638563598463469861994161337572602064276265297506360224069904586899702358097398616641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11244652663927958041505888197175597701923737508831136921819128970458575196289451244673703251275791989947560527032697128505921 : Int) * 464140338679442239298155983933549915853712180786532935638563598463469861994161337572602064276265297506360224069904586899702358097398616641 = (11244652663927958041505888197175597701923737508831136921819128970458575196289451244673703251275791989947560527032697128505921 : Int) * 464140338679442239298155983933549915853712180786532935638563598463469861994161337572602064276265297506360224069904586899702358097398616641 := rfl
  have hBridge19 : (q11EdgeS001G030082P00LogP5 * (q11EdgeS001G030082P00LogY ^ 2)) = q11EdgeS001G030082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P00LogY ^ 2) 5 q11EdgeS001G030082P00LogP5 q11EdgeS001G030082P00LogP6 q11EdgeS001G030082P00LogP5_exact hBridge19
def q11EdgeS001G030082P00LogPositive : QI := ⟨((1685819632513 : Rat) / 1099511627776), ((1685819632515 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082P00LogPositive_exact : logPos q11EdgeS001G030082P00LogArgument q11EdgeS001G030082P00LogK = q11EdgeS001G030082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082P00LogArgument q11EdgeS001G030082P00LogK q11EdgeS001G030082P00LogDown q11EdgeS001G030082P00LogUp q11EdgeS001G030082P00LogY q11EdgeS001G030082P00LogH0 q11EdgeS001G030082P00LogP6 q11EdgeS001G030082P00LogPositive
    q11EdgeS001G030082P00LogDown_exact q11EdgeS001G030082P00LogUp_exact q11EdgeS001G030082P00LogY_exact q11EdgeS001G030082P00LogH0_exact q11EdgeS001G030082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P00LogDown = N3.frac (159194942799) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G030082P00LogUp = N3.frac (1273559542393) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082P00LogY = N3.frac (21755989327) (296633896271) := rfl
  have hBridge7 : q11EdgeS001G030082P00LogH0 = N3.frac (18310134673999604246029570290394968640729420940661244458253755876264173586373037383855727775582709080658237334027824108) (18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465) := rfl
  have hBridge8 : q11EdgeS001G030082P00LogP6 = N3.frac (11244652663927958041505888197175597701923737508831136921819128970458575196289451244673703251275791989947560527032697128505921) (464140338679442239298155983933549915853712180786532935638563598463469861994161337572602064276265297506360224069904586899702358097398616641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (159194942799 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159194942798 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (296633896271 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296633896270 rfl
  have hInt15 : (0 : Int) * 296633896271 ≤ (21755989327 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21755989327 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G030082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5421653741334399610442658885819946552486729941009279694637824098932620771697071347366046857912221054350869836780668072538505927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21755989327 : Int) * (18310134673999604246029570290394968640729420940661244458253755876264173586373037383855727775582709080658237334027824108 : Int) * (5421653741334399610442658885819946552486729941009279694637824098932620771697071347366046857912221054350869836780668072538505927015 : Int) = (398355094543468014378843213364229228362208979479916334756306609901666893177607113963737215593394869964546593573742275214681295316 : Int) * 296633896271 * 18277256272766828914666071236664879482790286384443105195414830781763395070127762079359343796657138891021359195288591465 := rfl
  have hBridge21 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogH0) = N3.frac (398355094543468014378843213364229228362208979479916334756306609901666893177607113963737215593394869964546593573742275214681295316) (5421653741334399610442658885819946552486729941009279694637824098932620771697071347366046857912221054350869836780668072538505927015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5421653741334399610442658885819946552486729941009279694637824098932620771697071347366046857912221054350869836780668072538505927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5421653741334399610442658885819946552486729941009279694637824098932620771697071347366046857912221054350869836780668072538505927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (398355094543468014378843213364229228362208979479916334756306609901666893177607113963737215593394869964546593573742275214681295316 : Int) * (5421653741334399610442658885819946552486729941009279694637824098932620771697071347366046857912221054350869836780668072538505927015 : Int) = (796710189086936028757686426728458456724417958959832669512613219803333786355214227927474431186789739929093187147484550429362590632 : Int) * 1 * 5421653741334399610442658885819946552486729941009279694637824098932620771697071347366046857912221054350869836780668072538505927015 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogH0)) = N3.frac (796710189086936028757686426728458456724417958959832669512613219803333786355214227927474431186789739929093187147484550429362590632) (5421653741334399610442658885819946552486729941009279694637824098932620771697071347366046857912221054350869836780668072538505927015) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (464140338679442239298155983933549915853712180786532935638563598463469861994161337572602064276265297506360224069904586899702358097398616641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (137679757079024478332105161979722588296150837445721610023934793614049414025510739417149855666086154947778613669512394683273414772637838163625288445711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21755989327 : Int) * (11244652663927958041505888197175597701923737508831136921819128970458575196289451244673703251275791989947560527032697128505921 : Int) * (137679757079024478332105161979722588296150837445721610023934793614049414025510739417149855666086154947778613669512394683273414772637838163625288445711 : Int) = (244638543342238773047905926625407575147898560610079783116372603305733260266100231281807953532321329666771218115809853707798364732305167 : Int) * 296633896271 * 464140338679442239298155983933549915853712180786532935638563598463469861994161337572602064276265297506360224069904586899702358097398616641 := rfl
  have hBridge31 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogP6) = N3.frac (244638543342238773047905926625407575147898560610079783116372603305733260266100231281807953532321329666771218115809853707798364732305167) (137679757079024478332105161979722588296150837445721610023934793614049414025510739417149855666086154947778613669512394683273414772637838163625288445711) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (296633896271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (21755989327 : Int) * (21755989327 : Int) * (87991668416914387705441 : Int) = (473323071596537912929 : Int) * 296633896271 * 296633896271 := rfl
  have hBridge36 : (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) = N3.frac (473323071596537912929) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G030082P00LogY ^ 2) = (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogY) := pow_two q11EdgeS001G030082P00LogY
  have hBridge38 : (q11EdgeS001G030082P00LogY ^ 2) = N3.frac (473323071596537912929) (87991668416914387705441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 87991668416914387705441 - (473323071596537912929 : Int) * 1) * (87991668416914387705441 : Int) = (87518345345317849792512 : Int) * 1 * 87991668416914387705441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G030082P00LogY ^ 2)) = N3.frac (87518345345317849792512) (87991668416914387705441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (137679757079024478332105161979722588296150837445721610023934793614049414025510739417149855666086154947778613669512394683273414772637838163625288445711 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (87991668416914387705441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (136939152807168414935558192243408455591719267710736062047443697472021863691814597049592623517486945512889036128181469911892619677846245907419105329152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (87518345345317849792512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (244638543342238773047905926625407575147898560610079783116372603305733260266100231281807953532321329666771218115809853707798364732305167 : Int) * 87991668416914387705441 * (136939152807168414935558192243408455591719267710736062047443697472021863691814597049592623517486945512889036128181469911892619677846245907419105329152 : Int) = (244638543342238773047905926625407575147898560610079783116372603305733260266100231281807953532321329666771218115809853707798364732305167 : Int) * 137679757079024478332105161979722588296150837445721610023934793614049414025510739417149855666086154947778613669512394683273414772637838163625288445711 * (87518345345317849792512 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogP6) / ((1 : Rat) - (q11EdgeS001G030082P00LogY ^ 2))) = N3.frac (244638543342238773047905926625407575147898560610079783116372603305733260266100231281807953532321329666771218115809853707798364732305167) (136939152807168414935558192243408455591719267710736062047443697472021863691814597049592623517486945512889036128181469911892619677846245907419105329152) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (136939152807168414935558192243408455591719267710736062047443697472021863691814597049592623517486945512889036128181469911892619677846245907419105329152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (68469576403584207467779096121704227795859633855368031023721848736010931845907298524796311758743472756444518064090734955946309838923122953709552664576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (244638543342238773047905926625407575147898560610079783116372603305733260266100231281807953532321329666771218115809853707798364732305167 : Int) * (68469576403584207467779096121704227795859633855368031023721848736010931845907298524796311758743472756444518064090734955946309838923122953709552664576 : Int) = (244638543342238773047905926625407575147898560610079783116372603305733260266100231281807953532321329666771218115809853707798364732305167 : Int) * 1 * 136939152807168414935558192243408455591719267710736062047443697472021863691814597049592623517486945512889036128181469911892619677846245907419105329152 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogP6) / ((1 : Rat) - (q11EdgeS001G030082P00LogY ^ 2)))) = N3.frac (244638543342238773047905926625407575147898560610079783116372603305733260266100231281807953532321329666771218115809853707798364732305167) (68469576403584207467779096121704227795859633855368031023721848736010931845907298524796311758743472756444518064090734955946309838923122953709552664576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G030082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G030082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G030082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G030082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1273559542393 : Int) * 137438953472 - (159194942799 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G030082P00LogUp - q11EdgeS001G030082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1273559542392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (159194942799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1273559542392 : Int) = (1 : Int) * 1099511627776 * (159194942799 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G030082P00LogUp - q11EdgeS001G030082P00LogDown) / q11EdgeS001G030082P00LogDown) = N3.frac (1) (1273559542392) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5421653741334399610442658885819946552486729941009279694637824098932620771697071347366046857912221054350869836780668072538505927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (68469576403584207467779096121704227795859633855368031023721848736010931845907298524796311758743472756444518064090734955946309838923122953709552664576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((796710189086936028757686426728458456724417958959832669512613219803333786355214227927474431186789739929093187147484550429362590632 : Int) * 68469576403584207467779096121704227795859633855368031023721848736010931845907298524796311758743472756444518064090734955946309838923122953709552664576 - (244638543342238773047905926625407575147898560610079783116372603305733260266100231281807953532321329666771218115809853707798364732305167 : Int) * 5421653741334399610442658885819946552486729941009279694637824098932620771697071347366046857912221054350869836780668072538505927015) * (79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280 : Int) = (11621126244773709402654361534402248610480438927217727599368743016101731002413762800526581831122696292606006786566251719852436903727623544219533520023379 : Int) * 5421653741334399610442658885819946552486729941009279694637824098932620771697071347366046857912221054350869836780668072538505927015 * 68469576403584207467779096121704227795859633855368031023721848736010931845907298524796311758743472756444518064090734955946309838923122953709552664576 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogP6) / ((1 : Rat) - (q11EdgeS001G030082P00LogY ^ 2))))) = N3.frac (11621126244773709402654361534402248610480438927217727599368743016101731002413762800526581831122696292606006786566251719852436903727623544219533520023379) (79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G030082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7541881632436729395416722871834600744649684629721648772468446282395613315775197009672140129217978576058713756945114028369711672206516934541180928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((11621126244773709402654361534402248610480438927217727599368743016101731002413762800526581831122696292606006786566251719852436903727623544219533520023379 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280) * (7541881632436729395416722871834600744649684629721648772468446282395613315775197009672140129217978576058713756945114028369711672206516934541180928000000000000000000000 : Int) = (11563544942016243348864608403448153253992070327111044444254296738704905512373991539358711694387343080132149136982481328534807715238279390926278161135645235749404569827 : Int) * 79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogP6) / ((1 : Rat) - (q11EdgeS001G030082P00LogY ^ 2))))) + ((q11EdgeS001G030082P00LogK : Rat) * L2.lo)) = N3.frac (11563544942016243348864608403448153253992070327111044444254296738704905512373991539358711694387343080132149136982481328534807715238279390926278161135645235749404569827) (7541881632436729395416722871834600744649684629721648772468446282395613315775197009672140129217978576058713756945114028369711672206516934541180928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5421653741334399610442658885819946552486729941009279694637824098932620771697071347366046857912221054350869836780668072538505927015 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68469576403584207467779096121704227795859633855368031023721848736010931845907298524796311758743472756444518064090734955946309838923122953709552664576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((796710189086936028757686426728458456724417958959832669512613219803333786355214227927474431186789739929093187147484550429362590632 : Int) * 68469576403584207467779096121704227795859633855368031023721848736010931845907298524796311758743472756444518064090734955946309838923122953709552664576 + (244638543342238773047905926625407575147898560610079783116372603305733260266100231281807953532321329666771218115809853707798364732305167 : Int) * 5421653741334399610442658885819946552486729941009279694637824098932620771697071347366046857912221054350869836780668072538505927015) * (79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280 : Int) = (11621126244774274517689482105967989273170943618716319245043752300400729823127399044357796522656957268978666448837781961366284424489688558442065144959149 : Int) * 5421653741334399610442658885819946552486729941009279694637824098932620771697071347366046857912221054350869836780668072538505927015 * 68469576403584207467779096121704227795859633855368031023721848736010931845907298524796311758743472756444518064090734955946309838923122953709552664576 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogP6) / ((1 : Rat) - (q11EdgeS001G030082P00LogY ^ 2))))) = N3.frac (11621126244774274517689482105967989273170943618716319245043752300400729823127399044357796522656957268978666448837781961366284424489688558442065144959149) (79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1273559542392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((11621126244774274517689482105967989273170943618716319245043752300400729823127399044357796522656957268978666448837781961366284424489688558442065144959149 : Int) * 1273559542392 + (1 : Int) * 79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280) * (79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280 : Int) = (11621126244836370052380861545239046233165291534949381785232069275123360012646109110283154399606066140966763910883540959921286630613913194861349379362989 : Int) * 79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280 * 1273559542392 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogP6) / ((1 : Rat) - (q11EdgeS001G030082P00LogY ^ 2))))) + ((q11EdgeS001G030082P00LogUp - q11EdgeS001G030082P00LogDown) / q11EdgeS001G030082P00LogDown)) = N3.frac (11621126244836370052380861545239046233165291534949381785232069275123360012646109110283154399606066140966763910883540959921286630613913194861349379362989) (79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G030082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (7541881632436729395416722871834600744649684629721648772468446282395613315775197009672140129217978576058713756945114028369711672206516934541180928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((11621126244836370052380861545239046233165291534949381785232069275123360012646109110283154399606066140966763910883540959921286630613913194861349379362989 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280) * (7541881632436729395416722871834600744649684629721648772468446282395613315775197009672140129217978576058713756945114028369711672206516934541180928000000000000000000000 : Int) = (11563544942022219134109041304099043331767588965700215944657869013220775526745591097267414336928028324497177194508114822161997023749473548373144371602747516749834587933 : Int) * 79082360746139759625284856020568383104217877102950075832398735290092626282022929796139740081348711033693418364024798874117987863956207011534533327585280 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogP6) / ((1 : Rat) - (q11EdgeS001G030082P00LogY ^ 2))))) + ((q11EdgeS001G030082P00LogUp - q11EdgeS001G030082P00LogDown) / q11EdgeS001G030082P00LogDown)) + ((q11EdgeS001G030082P00LogK : Rat) * L2.hi)) = N3.frac (11563544942022219134109041304099043331767588965700215944657869013220775526745591097267414336928028324497177194508114822161997023749473548373144371602747516749834587933) (7541881632436729395416722871834600744649684629721648772468446282395613315775197009672140129217978576058713756945114028369711672206516934541180928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7541881632436729395416722871834600744649684629721648772468446282395613315775197009672140129217978576058713756945114028369711672206516934541180928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1685819632513 : Int) * 7541881632436729395416722871834600744649684629721648772468446282395613315775197009672140129217978576058713756945114028369711672206516934541180928000000000000000000000 ≤ (11563544942016243348864608403448153253992070327111044444254296738704905512373991539358711694387343080132149136982481328534807715238279390926278161135645235749404569827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6179569837614608821118890054524922159438849326309433979304940743210698961085287009621655923861057148131913515725080317846958390901037057609001830887085793257824714752 rfl
  have hInt114 : (11563544942016243348864608403448153253992070327111044444254296738704905512373991539358711694387343080132149136982481328534807715238279390926278161135645235749404569827 : Int) * 1099511627776 < ((1685819632513 : Int)+1) * 7541881632436729395416722871834600744649684629721648772468446282395613315775197009672140129217978576058713756945114028369711672206516934541180928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1362311794822120574297832817309678585210835303412214793163505539184914354689910000050484205356921427926800241220033710522753281305479876932179097112914206742175285247 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogP6) / ((1 : Rat) - (q11EdgeS001G030082P00LogY ^ 2))))) + ((q11EdgeS001G030082P00LogK : Rat) * L2.lo))) = N3.frac (1685819632513) 1099511627776 := root129_rdn_cert (1685819632513 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7541881632436729395416722871834600744649684629721648772468446282395613315775197009672140129217978576058713756945114028369711672206516934541180928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1685819632515 : Int)-1) * 7541881632436729395416722871834600744649684629721648772468446282395613315775197009672140129217978576058713756945114028369711672206516934541180928000000000000000000000 < (11563544942022219134109041304099043331767588965700215944657869013220775526745591097267414336928028324497177194508114822161997023749473548373144371602747516749834587933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5208133566524100062371606500898060852596569232547777685043456307361029306349706896211013132899409629993849182396605382324185890679219423844059183552452756959037227007 rfl
  have hInt118 : (11563544942022219134109041304099043331767588965700215944657869013220775526745591097267414336928028324497177194508114822161997023749473548373144371602747516749834587933 : Int) * 1099511627776 ≤ (1685819632515 : Int) * 7541881632436729395416722871834600744649684629721648772468446282395613315775197009672140129217978576058713756945114028369711672206516934541180928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2333748065912629333045116370936539892053115397173871087424989975034584009425490113461126996318568946064864574548508646045525781527297510697121744447547243040962772992 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogP6) / ((1 : Rat) - (q11EdgeS001G030082P00LogY ^ 2))))) + ((q11EdgeS001G030082P00LogUp - q11EdgeS001G030082P00LogDown) / q11EdgeS001G030082P00LogDown)) + ((q11EdgeS001G030082P00LogK : Rat) * L2.hi))) = N3.frac (1685819632515) 1099511627776 := root129_rup_cert (1685819632515 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G030082P00LogPositive.lo = N3.frac (1685819632513) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G030082P00LogPositive.hi = N3.frac (1685819632515) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1685819632513 : Int) * 1099511627776 = (1685819632513 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogP6) / ((1 : Rat) - (q11EdgeS001G030082P00LogY ^ 2))))) + ((q11EdgeS001G030082P00LogK : Rat) * L2.lo))) = q11EdgeS001G030082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1685819632515 : Int) * 1099511627776 = (1685819632515 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G030082P00LogY * q11EdgeS001G030082P00LogP6) / ((1 : Rat) - (q11EdgeS001G030082P00LogY ^ 2))))) + ((q11EdgeS001G030082P00LogUp - q11EdgeS001G030082P00LogDown) / q11EdgeS001G030082P00LogDown)) + ((q11EdgeS001G030082P00LogK : Rat) * L2.hi))) = q11EdgeS001G030082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G030082P00LogValue : QI := ⟨((1685819632513 : Rat) / 1099511627776), ((1685819632515 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082P00LogValue_exact : logI q11EdgeS001G030082P00LogArgument = q11EdgeS001G030082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082P00LogArgument q11EdgeS001G030082P00LogK q11EdgeS001G030082P00LogPositive q11EdgeS001G030082P00LogValue q11EdgeS001G030082P00LogK_exact q11EdgeS001G030082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P00LogArgument = N3.frac (186414757494569578047369235856579819172721) (40234709613440722488007594507218025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt7 : (0 : Int) * 40234709613440722488007594507218025000000 < (186414757494569578047369235856579819172721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 186414757494569578047369235856579819172720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P00LogPositive.lo = N3.frac (1685819632513) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G030082P00LogPositive.hi = N3.frac (1685819632515) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G030082P00LogValue.lo = N3.frac (1685819632513) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G030082P00LogValue.hi = N3.frac (1685819632515) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1685819632513 : Int) * 1099511627776 = (1685819632513 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G030082P00LogPositive.lo = q11EdgeS001G030082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1685819632515 : Int) * 1099511627776 = (1685819632515 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G030082P00LogPositive.hi = q11EdgeS001G030082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082P00AtanMagnitude : Rat := ((431045516500714558311 : Rat) / 24789517930000000000)
def q11EdgeS001G030082P00AtanReduced : Rat := ((24789517930000000000 : Rat) / 431045516500714558311)
def q11EdgeS001G030082P00AtanRatio : Rat := ((24789517930000000000 : Rat) / 431045516500714558311)
def q11EdgeS001G030082P00AtanDown : Rat := ((63233143989 : Rat) / 1099511627776)
def q11EdgeS001G030082P00AtanUp : Rat := ((31616571995 : Rat) / 549755813888)
def q11EdgeS001G030082P00AtanIndex : Nat := 0
theorem q11EdgeS001G030082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082P00AtanArgument = q11EdgeS001G030082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082P00AtanArgument = N3.frac (431045516500714558311) (24789517930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (0 : Int) * 24789517930000000000 ≤ (431045516500714558311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431045516500714558311 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082P00AtanMagnitude = N3.frac (431045516500714558311) (24789517930000000000) := rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (431045516500714558311 : Int) * 24789517930000000000 = (431045516500714558311 : Int) * 24789517930000000000 := rfl
  have hBridge11 : q11EdgeS001G030082P00AtanArgument = q11EdgeS001G030082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082P00AtanMagnitude = q11EdgeS001G030082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G030082P00AtanMagnitude = N3.frac (431045516500714558311) (24789517930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (1 : Int) * 24789517930000000000 < (431045516500714558311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406255998570714558310 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (431045516500714558311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (431045516500714558311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24789517930000000000 * (431045516500714558311 : Int) = (24789517930000000000 : Int) * 1 * (431045516500714558311 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082P00AtanMagnitude) = N3.frac (24789517930000000000) (431045516500714558311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082P00AtanReduced = N3.frac (24789517930000000000) (431045516500714558311) := rfl
  have hInt14 : (431045516500714558311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (431045516500714558311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24789517930000000000 : Int) * 431045516500714558311 = (24789517930000000000 : Int) * 431045516500714558311 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082P00AtanMagnitude) = q11EdgeS001G030082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082P00AtanIndex_exact : atIdx q11EdgeS001G030082P00AtanReduced = q11EdgeS001G030082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G030082P00AtanReduced = N3.frac (24789517930000000000) (431045516500714558311) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (431045516500714558311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431045516500714558310 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24789517930000000000 : Int) * 8 < (1 : Int) * 431045516500714558311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232729373060714558310 rfl
  have hBridge13 : q11EdgeS001G030082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082P00AtanIndex]
theorem q11EdgeS001G030082P00AtanRatio_exact : (q11EdgeS001G030082P00AtanReduced - (q11EdgeS001G030082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082P00AtanReduced * ((q11EdgeS001G030082P00AtanIndex : Rat) / 4)) = q11EdgeS001G030082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G030082P00AtanReduced = N3.frac (24789517930000000000) (431045516500714558311) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (431045516500714558311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (431045516500714558311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24789517930000000000 : Int) * 1 - (0 : Int) * 431045516500714558311) * (431045516500714558311 : Int) = (24789517930000000000 : Int) * 431045516500714558311 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082P00AtanReduced - ((q11EdgeS001G030082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (24789517930000000000) (431045516500714558311) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (431045516500714558311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24789517930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 431045516500714558311 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082P00AtanReduced * ((q11EdgeS001G030082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082P00AtanReduced * ((q11EdgeS001G030082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (431045516500714558311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (431045516500714558311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24789517930000000000 : Int) * 1 * (431045516500714558311 : Int) = (24789517930000000000 : Int) * 431045516500714558311 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P00AtanReduced - ((q11EdgeS001G030082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P00AtanReduced * ((q11EdgeS001G030082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24789517930000000000) (431045516500714558311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082P00AtanRatio = N3.frac (24789517930000000000) (431045516500714558311) := rfl
  have hInt35 : (431045516500714558311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (431045516500714558311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24789517930000000000 : Int) * 431045516500714558311 = (24789517930000000000 : Int) * 431045516500714558311 := rfl
  have hBridge38 : ((q11EdgeS001G030082P00AtanReduced - ((q11EdgeS001G030082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P00AtanReduced * ((q11EdgeS001G030082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082P00AtanDown_exact : rdn q11EdgeS001G030082P00AtanRatio = q11EdgeS001G030082P00AtanDown := by
  have hBridge1 : q11EdgeS001G030082P00AtanRatio = N3.frac (24789517930000000000) (431045516500714558311) := rfl
  have hInt2 : 0 < (431045516500714558311 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (63233143989 : Int) * 431045516500714558311 ≤ (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 294078936612000357421 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 < ((63233143989 : Int)+1) * 431045516500714558311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 136966579888714200889 rfl
  have hBridge5 : (rdn q11EdgeS001G030082P00AtanRatio) = N3.frac (63233143989) 1099511627776 := root129_rdn_cert (63233143989 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63233143989 : Int) * 1099511627776 = (63233143989 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082P00AtanRatio) = q11EdgeS001G030082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082P00AtanUp_exact : rup q11EdgeS001G030082P00AtanRatio = q11EdgeS001G030082P00AtanUp := by
  have hBridge1 : q11EdgeS001G030082P00AtanRatio = N3.frac (24789517930000000000) (431045516500714558311) := rfl
  have hInt2 : 0 < (431045516500714558311 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((63233143990 : Int)-1) * 431045516500714558311 < (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 294078936612000357420 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 ≤ (63233143990 : Int) * 431045516500714558311 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 136966579888714200890 rfl
  have hBridge5 : (rup q11EdgeS001G030082P00AtanRatio) = N3.frac (63233143990) 1099511627776 := root129_rup_cert (63233143990 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P00AtanUp = N3.frac (31616571995) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (63233143990 : Int) * 549755813888 = (31616571995 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082P00AtanRatio) = q11EdgeS001G030082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082P00AtanH0 : Rat := ((993072329869888394661596932167610748540800956553731065342263798594498325691348935809814117519528375338873167706706490851797 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G030082P00AtanH1 : Rat := ((820726928166839474218859494154458218587513496240074586745298194472217616389966773580881521937348809 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G030082P00AtanH2 : Rat := ((135726644344287705597993122510565969319776565483630154956606696743793551077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G030082P00AtanH3 : Rat := ((16035274028117912130380434270568694296745720738135 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G030082P00AtanH4 : Rat := ((13262198141272318460278847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G030082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P00AtanP1 : Rat := ((3998430498733606832121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G030082P00AtanP2 : Rat := ((15987446453203079866725723836650609077358641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G030082P00AtanP3 : Rat := ((63924693495357624272884338284098578645772382858579457250195707561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G030082P00AtanP4 : Rat := ((255598444094035738198961013984504000743740713576280378823581771560075214109097337366881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G030082P00AtanP5 : Rat := ((1021992614294449240383551389958944795459541511536748368893309782397931411432482562841397706489291569952384601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G030082P00AtanP6 : Rat := ((4086366438475417359086135023914347796247190524470548078636334287482567415679470456882667942178685003725399149506240835949432568721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G030082P00AtanH6_exact : hsum (-q11EdgeS001G030082P00AtanDown ^ 2) 6 0 = q11EdgeS001G030082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63233143989 : Int) * (63233143989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3998430498733606832121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00AtanDown ^ 2) = (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) := pow_two q11EdgeS001G030082P00AtanDown
  have hBridge8 : (q11EdgeS001G030082P00AtanDown ^ 2) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P00AtanDown ^ 2)) = N3.frac (-3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082P00AtanH5_exact : hsum (-q11EdgeS001G030082P00AtanDown ^ 2) 5 1 = q11EdgeS001G030082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63233143989 : Int) * (63233143989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3998430498733606832121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00AtanDown ^ 2) = (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) := pow_two q11EdgeS001G030082P00AtanDown
  have hBridge8 : (q11EdgeS001G030082P00AtanDown ^ 2) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P00AtanDown ^ 2)) = N3.frac (-3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3998430498733606832121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH6)) = q11EdgeS001G030082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P00AtanDown ^ 2) 5 0 q11EdgeS001G030082P00AtanH6 q11EdgeS001G030082P00AtanH5 q11EdgeS001G030082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4c323eb4a091e08e : q11EdgeS001G030082P00AtanH4 = N3.frac (13262198141272318460278847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P00AtanH4_exact : hsum (-q11EdgeS001G030082P00AtanDown ^ 2) 4 2 = q11EdgeS001G030082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63233143989 : Int) * (63233143989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3998430498733606832121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00AtanDown ^ 2) = (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) := pow_two q11EdgeS001G030082P00AtanDown
  have hBridge8 : (q11EdgeS001G030082P00AtanDown ^ 2) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P00AtanDown ^ 2)) = N3.frac (-3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P00AtanH4 = N3.frac (13262198141272318460278847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c323eb4a091e08e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3998430498733606832121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3998430498733606832121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH5) = N3.frac (-3998430498733606832121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3998430498733606832121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13262198141272318460278847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH5)) = N3.frac (13262198141272318460278847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13262198141272318460278847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13262198141272318460278847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH5)) = q11EdgeS001G030082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P00AtanDown ^ 2) 4 1 q11EdgeS001G030082P00AtanH5 q11EdgeS001G030082P00AtanH4 q11EdgeS001G030082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bea924adf0c49733 : q11EdgeS001G030082P00AtanH3 = N3.frac (16035274028117912130380434270568694296745720738135) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P00AtanH3_exact : hsum (-q11EdgeS001G030082P00AtanDown ^ 2) 3 3 = q11EdgeS001G030082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63233143989 : Int) * (63233143989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3998430498733606832121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00AtanDown ^ 2) = (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) := pow_two q11EdgeS001G030082P00AtanDown
  have hBridge8 : (q11EdgeS001G030082P00AtanDown ^ 2) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P00AtanDown ^ 2)) = N3.frac (-3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P00AtanH3 = N3.frac (16035274028117912130380434270568694296745720738135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bea924adf0c49733
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P00AtanH4 = N3.frac (13262198141272318460278847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4c323eb4a091e08e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3998430498733606832121 : Int) * (13262198141272318460278847 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-5891997503145709980014127044345559924219604943 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH4) = N3.frac (-5891997503145709980014127044345559924219604943) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-5891997503145709980014127044345559924219604943 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16035274028117912130380434270568694296745720738135 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH4)) = N3.frac (16035274028117912130380434270568694296745720738135) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16035274028117912130380434270568694296745720738135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16035274028117912130380434270568694296745720738135 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH4)) = q11EdgeS001G030082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P00AtanDown ^ 2) 3 2 q11EdgeS001G030082P00AtanH4 q11EdgeS001G030082P00AtanH3 q11EdgeS001G030082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4cb9a131d0a328b1 : q11EdgeS001G030082P00AtanH2 = N3.frac (135726644344287705597993122510565969319776565483630154956606696743793551077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P00AtanH2_exact : hsum (-q11EdgeS001G030082P00AtanDown ^ 2) 2 4 = q11EdgeS001G030082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63233143989 : Int) * (63233143989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3998430498733606832121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00AtanDown ^ 2) = (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) := pow_two q11EdgeS001G030082P00AtanDown
  have hBridge8 : (q11EdgeS001G030082P00AtanDown ^ 2) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P00AtanDown ^ 2)) = N3.frac (-3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P00AtanH2 = N3.frac (135726644344287705597993122510565969319776565483630154956606696743793551077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4cb9a131d0a328b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P00AtanH3 = N3.frac (16035274028117912130380434270568694296745720738135) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bea924adf0c49733
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-3998430498733606832121 : Int) * (16035274028117912130380434270568694296745720738135 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-64115928729577555984157009327751279787938915158500963751396151147634335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH3) = N3.frac (-64115928729577555984157009327751279787938915158500963751396151147634335) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-64115928729577555984157009327751279787938915158500963751396151147634335 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135726644344287705597993122510565969319776565483630154956606696743793551077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH3)) = N3.frac (135726644344287705597993122510565969319776565483630154956606696743793551077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135726644344287705597993122510565969319776565483630154956606696743793551077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135726644344287705597993122510565969319776565483630154956606696743793551077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH3)) = q11EdgeS001G030082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P00AtanDown ^ 2) 2 3 q11EdgeS001G030082P00AtanH3 q11EdgeS001G030082P00AtanH2 q11EdgeS001G030082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_80896afad5fcb51c : q11EdgeS001G030082P00AtanH1 = N3.frac (820726928166839474218859494154458218587513496240074586745298194472217616389966773580881521937348809) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P00AtanH1_exact : hsum (-q11EdgeS001G030082P00AtanDown ^ 2) 1 5 = q11EdgeS001G030082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63233143989 : Int) * (63233143989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3998430498733606832121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00AtanDown ^ 2) = (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) := pow_two q11EdgeS001G030082P00AtanDown
  have hBridge8 : (q11EdgeS001G030082P00AtanDown ^ 2) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P00AtanDown ^ 2)) = N3.frac (-3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P00AtanH1 = N3.frac (820726928166839474218859494154458218587513496240074586745298194472217616389966773580881521937348809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80896afad5fcb51c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P00AtanH2 = N3.frac (135726644344287705597993122510565969319776565483630154956606696743793551077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4cb9a131d0a328b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3998430498733606832121 : Int) * (135726644344287705597993122510565969319776565483630154956606696743793551077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-542693554236969167741287573606448511509248289078909894770941513112326011859946059319627177744317 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH2) = N3.frac (-542693554236969167741287573606448511509248289078909894770941513112326011859946059319627177744317) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-542693554236969167741287573606448511509248289078909894770941513112326011859946059319627177744317 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820726928166839474218859494154458218587513496240074586745298194472217616389966773580881521937348809 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH2)) = N3.frac (820726928166839474218859494154458218587513496240074586745298194472217616389966773580881521937348809) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820726928166839474218859494154458218587513496240074586745298194472217616389966773580881521937348809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820726928166839474218859494154458218587513496240074586745298194472217616389966773580881521937348809 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH2)) = q11EdgeS001G030082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P00AtanDown ^ 2) 1 4 q11EdgeS001G030082P00AtanH2 q11EdgeS001G030082P00AtanH1 q11EdgeS001G030082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_336a332e2c9aee59 : q11EdgeS001G030082P00AtanH0 = N3.frac (993072329869888394661596932167610748540800956553731065342263798594498325691348935809814117519528375338873167706706490851797) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P00AtanH0_exact : hsum (-q11EdgeS001G030082P00AtanDown ^ 2) 0 6 = q11EdgeS001G030082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63233143989 : Int) * (63233143989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3998430498733606832121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P00AtanDown ^ 2) = (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) := pow_two q11EdgeS001G030082P00AtanDown
  have hBridge8 : (q11EdgeS001G030082P00AtanDown ^ 2) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P00AtanDown ^ 2)) = N3.frac (-3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P00AtanH0 = N3.frac (993072329869888394661596932167610748540800956553731065342263798594498325691348935809814117519528375338873167706706490851797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_336a332e2c9aee59
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P00AtanH1 = N3.frac (820726928166839474218859494154458218587513496240074586745298194472217616389966773580881521937348809) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_80896afad5fcb51c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-3998430498733606832121 : Int) * (820726928166839474218859494154458218587513496240074586745298194472217616389966773580881521937348809 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1093873193571412355931949053548823076135773685519987097540053673651008785134924122599343493324689763949553502801294097963 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH1) = N3.frac (-1093873193571412355931949053548823076135773685519987097540053673651008785134924122599343493324689763949553502801294097963) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1093873193571412355931949053548823076135773685519987097540053673651008785134924122599343493324689763949553502801294097963 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993072329869888394661596932167610748540800956553731065342263798594498325691348935809814117519528375338873167706706490851797 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH1)) = N3.frac (993072329869888394661596932167610748540800956553731065342263798594498325691348935809814117519528375338873167706706490851797) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993072329869888394661596932167610748540800956553731065342263798594498325691348935809814117519528375338873167706706490851797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993072329869888394661596932167610748540800956553731065342263798594498325691348935809814117519528375338873167706706490851797 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P00AtanDown ^ 2)) * q11EdgeS001G030082P00AtanH1)) = q11EdgeS001G030082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P00AtanDown ^ 2) 0 5 q11EdgeS001G030082P00AtanH1 q11EdgeS001G030082P00AtanH0 q11EdgeS001G030082P00AtanH1_exact hBridge33
theorem q11EdgeS001G030082P00AtanP0_exact : (q11EdgeS001G030082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G030082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_54418f72db3f851e : q11EdgeS001G030082P00AtanP1 = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P00AtanP1_exact : (q11EdgeS001G030082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G030082P00AtanP1 = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_54418f72db3f851e
  have hBridge2 : q11EdgeS001G030082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63233143989 : Int) * (63233143989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3998430498733606832121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P00AtanDown ^ 2) = (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) := pow_two q11EdgeS001G030082P00AtanDown
  have hBridge10 : (q11EdgeS001G030082P00AtanDown ^ 2) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3998430498733606832121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3998430498733606832121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P00AtanP0 * (q11EdgeS001G030082P00AtanDown ^ 2)) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3998430498733606832121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3998430498733606832121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P00AtanP0 * (q11EdgeS001G030082P00AtanDown ^ 2)) = q11EdgeS001G030082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P00AtanDown ^ 2) 0 q11EdgeS001G030082P00AtanP0 q11EdgeS001G030082P00AtanP1 q11EdgeS001G030082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e6ab1a226f9ab97d : q11EdgeS001G030082P00AtanP2 = N3.frac (15987446453203079866725723836650609077358641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P00AtanP2_exact : (q11EdgeS001G030082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G030082P00AtanP2 = N3.frac (15987446453203079866725723836650609077358641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e6ab1a226f9ab97d
  have hBridge2 : q11EdgeS001G030082P00AtanP1 = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_54418f72db3f851e
  have hBridge3 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63233143989 : Int) * (63233143989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3998430498733606832121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P00AtanDown ^ 2) = (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) := pow_two q11EdgeS001G030082P00AtanDown
  have hBridge10 : (q11EdgeS001G030082P00AtanDown ^ 2) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3998430498733606832121 : Int) * (3998430498733606832121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (15987446453203079866725723836650609077358641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P00AtanP1 * (q11EdgeS001G030082P00AtanDown ^ 2)) = N3.frac (15987446453203079866725723836650609077358641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15987446453203079866725723836650609077358641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (15987446453203079866725723836650609077358641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P00AtanP1 * (q11EdgeS001G030082P00AtanDown ^ 2)) = q11EdgeS001G030082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P00AtanDown ^ 2) 1 q11EdgeS001G030082P00AtanP1 q11EdgeS001G030082P00AtanP2 q11EdgeS001G030082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c88d1e0a6f411245 : q11EdgeS001G030082P00AtanP3 = N3.frac (63924693495357624272884338284098578645772382858579457250195707561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P00AtanP3_exact : (q11EdgeS001G030082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G030082P00AtanP3 = N3.frac (63924693495357624272884338284098578645772382858579457250195707561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c88d1e0a6f411245
  have hBridge2 : q11EdgeS001G030082P00AtanP2 = N3.frac (15987446453203079866725723836650609077358641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e6ab1a226f9ab97d
  have hBridge3 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63233143989 : Int) * (63233143989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3998430498733606832121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P00AtanDown ^ 2) = (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) := pow_two q11EdgeS001G030082P00AtanDown
  have hBridge10 : (q11EdgeS001G030082P00AtanDown ^ 2) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15987446453203079866725723836650609077358641 : Int) * (3998430498733606832121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (63924693495357624272884338284098578645772382858579457250195707561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P00AtanP2 * (q11EdgeS001G030082P00AtanDown ^ 2)) = N3.frac (63924693495357624272884338284098578645772382858579457250195707561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63924693495357624272884338284098578645772382858579457250195707561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (63924693495357624272884338284098578645772382858579457250195707561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P00AtanP2 * (q11EdgeS001G030082P00AtanDown ^ 2)) = q11EdgeS001G030082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P00AtanDown ^ 2) 2 q11EdgeS001G030082P00AtanP2 q11EdgeS001G030082P00AtanP3 q11EdgeS001G030082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aa9c763d1f42f4c4 : q11EdgeS001G030082P00AtanP4 = N3.frac (255598444094035738198961013984504000743740713576280378823581771560075214109097337366881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P00AtanP4_exact : (q11EdgeS001G030082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G030082P00AtanP4 = N3.frac (255598444094035738198961013984504000743740713576280378823581771560075214109097337366881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa9c763d1f42f4c4
  have hBridge2 : q11EdgeS001G030082P00AtanP3 = N3.frac (63924693495357624272884338284098578645772382858579457250195707561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c88d1e0a6f411245
  have hBridge3 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63233143989 : Int) * (63233143989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3998430498733606832121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P00AtanDown ^ 2) = (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) := pow_two q11EdgeS001G030082P00AtanDown
  have hBridge10 : (q11EdgeS001G030082P00AtanDown ^ 2) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (63924693495357624272884338284098578645772382858579457250195707561 : Int) * (3998430498733606832121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (255598444094035738198961013984504000743740713576280378823581771560075214109097337366881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P00AtanP3 * (q11EdgeS001G030082P00AtanDown ^ 2)) = N3.frac (255598444094035738198961013984504000743740713576280378823581771560075214109097337366881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255598444094035738198961013984504000743740713576280378823581771560075214109097337366881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (255598444094035738198961013984504000743740713576280378823581771560075214109097337366881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P00AtanP3 * (q11EdgeS001G030082P00AtanDown ^ 2)) = q11EdgeS001G030082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P00AtanDown ^ 2) 3 q11EdgeS001G030082P00AtanP3 q11EdgeS001G030082P00AtanP4 q11EdgeS001G030082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_964fdea0a06c1b52 : q11EdgeS001G030082P00AtanP5 = N3.frac (1021992614294449240383551389958944795459541511536748368893309782397931411432482562841397706489291569952384601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P00AtanP5_exact : (q11EdgeS001G030082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G030082P00AtanP5 = N3.frac (1021992614294449240383551389958944795459541511536748368893309782397931411432482562841397706489291569952384601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_964fdea0a06c1b52
  have hBridge2 : q11EdgeS001G030082P00AtanP4 = N3.frac (255598444094035738198961013984504000743740713576280378823581771560075214109097337366881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aa9c763d1f42f4c4
  have hBridge3 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63233143989 : Int) * (63233143989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3998430498733606832121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P00AtanDown ^ 2) = (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) := pow_two q11EdgeS001G030082P00AtanDown
  have hBridge10 : (q11EdgeS001G030082P00AtanDown ^ 2) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255598444094035738198961013984504000743740713576280378823581771560075214109097337366881 : Int) * (3998430498733606832121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1021992614294449240383551389958944795459541511536748368893309782397931411432482562841397706489291569952384601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P00AtanP4 * (q11EdgeS001G030082P00AtanDown ^ 2)) = N3.frac (1021992614294449240383551389958944795459541511536748368893309782397931411432482562841397706489291569952384601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1021992614294449240383551389958944795459541511536748368893309782397931411432482562841397706489291569952384601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1021992614294449240383551389958944795459541511536748368893309782397931411432482562841397706489291569952384601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P00AtanP4 * (q11EdgeS001G030082P00AtanDown ^ 2)) = q11EdgeS001G030082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P00AtanDown ^ 2) 4 q11EdgeS001G030082P00AtanP4 q11EdgeS001G030082P00AtanP5 q11EdgeS001G030082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5dfb05a26963d452 : q11EdgeS001G030082P00AtanP6 = N3.frac (4086366438475417359086135023914347796247190524470548078636334287482567415679470456882667942178685003725399149506240835949432568721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P00AtanP6_exact : (q11EdgeS001G030082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G030082P00AtanP6 = N3.frac (4086366438475417359086135023914347796247190524470548078636334287482567415679470456882667942178685003725399149506240835949432568721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5dfb05a26963d452
  have hBridge2 : q11EdgeS001G030082P00AtanP5 = N3.frac (1021992614294449240383551389958944795459541511536748368893309782397931411432482562841397706489291569952384601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_964fdea0a06c1b52
  have hBridge3 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63233143989 : Int) * (63233143989 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3998430498733606832121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P00AtanDown ^ 2) = (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanDown) := pow_two q11EdgeS001G030082P00AtanDown
  have hBridge10 : (q11EdgeS001G030082P00AtanDown ^ 2) = N3.frac (3998430498733606832121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1021992614294449240383551389958944795459541511536748368893309782397931411432482562841397706489291569952384601 : Int) * (3998430498733606832121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (4086366438475417359086135023914347796247190524470548078636334287482567415679470456882667942178685003725399149506240835949432568721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P00AtanP5 * (q11EdgeS001G030082P00AtanDown ^ 2)) = N3.frac (4086366438475417359086135023914347796247190524470548078636334287482567415679470456882667942178685003725399149506240835949432568721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4086366438475417359086135023914347796247190524470548078636334287482567415679470456882667942178685003725399149506240835949432568721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (4086366438475417359086135023914347796247190524470548078636334287482567415679470456882667942178685003725399149506240835949432568721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P00AtanP5 * (q11EdgeS001G030082P00AtanDown ^ 2)) = q11EdgeS001G030082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P00AtanDown ^ 2) 5 q11EdgeS001G030082P00AtanP5 q11EdgeS001G030082P00AtanP6 q11EdgeS001G030082P00AtanP5_exact hBridge19
def q11EdgeS001G030082P00AtanSeries : QI := ⟨((986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539 : Rat) / (5005 * 2 ^ 520)), ((986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G030082P00AtanShifted : QI := ⟨((986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539 : Rat) / (5005 * 2 ^ 520)), ((986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G030082P00AtanPositive : QI := ⟨((495873748102298506383779250343532815463030707173689835317024535252508342935210981475242861088200260184975173659106138952096415003083610953645731701952562121677499203004937423 : Rat) / (95462799072265625 * 2 ^ 520)), ((495873748102596521034952867071533347350960046869165420696437469329509744208177579997018859065778146581854408275174980762068296009478983292992734210960492386145021490926701361 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G030082P00AtanValue : QI := ⟨((1663945257115 : Rat) / 1099511627776), ((1663945257117 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_46903e4791a4f1aa : q11EdgeS001G030082P00AtanSeries.lo = N3.frac (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cb19a185616e647b : q11EdgeS001G030082P00AtanSeries.hi = N3.frac (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P00AtanSeries_exact : atser q11EdgeS001G030082P00AtanRatio = q11EdgeS001G030082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082P00AtanRatio q11EdgeS001G030082P00AtanDown q11EdgeS001G030082P00AtanUp q11EdgeS001G030082P00AtanH0 q11EdgeS001G030082P00AtanP6 q11EdgeS001G030082P00AtanSeries
    q11EdgeS001G030082P00AtanDown_exact q11EdgeS001G030082P00AtanUp_exact q11EdgeS001G030082P00AtanH0_exact q11EdgeS001G030082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P00AtanDown = N3.frac (63233143989) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G030082P00AtanUp = N3.frac (31616571995) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G030082P00AtanH0 = N3.frac (993072329869888394661596932167610748540800956553731065342263798594498325691348935809814117519528375338873167706706490851797) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_336a332e2c9aee59
  have hBridge7 : q11EdgeS001G030082P00AtanP6 = N3.frac (4086366438475417359086135023914347796247190524470548078636334287482567415679470456882667942178685003725399149506240835949432568721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_5dfb05a26963d452
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (63233143989 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63233143989 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (63233143989 : Int) * (993072329869888394661596932167610748540800956553731065342263798594498325691348935809814117519528375338873167706706490851797 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (62795085626154358494996817740435196344584538527151009669969734343748008451660485229703894412437305277174203682606716456992590960398233 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanH0) = N3.frac (62795085626154358494996817740435196344584538527151009669969734343748008451660485229703894412437305277174203682606716456992590960398233) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63233143989 : Int) * (4086366438475417359086135023914347796247190524470548078636334287482567415679470456882667942178685003725399149506240835949432568721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (258393797395933175503963693420671912603123432270562594646158620767522905723059571671333358066259115207243165837226265033702197140781130568069 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanP6) = N3.frac (258393797395933175503963693420671912603123432270562594646158620767522905723059571671333358066259115207243165837226265033702197140781130568069) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (258393797395933175503963693420671912603123432270562594646158620767522905723059571671333358066259115207243165837226265033702197140781130568069 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (258393797395933175503963693420671912603123432270562594646158620767522905723059571671333358066259115207243165837226265033702197140781130568069 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanP6) / (13 : Rat)) = N3.frac (258393797395933175503963693420671912603123432270562594646158620767522905723059571671333358066259115207243165837226265033702197140781130568069) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((62795085626154358494996817740435196344584538527151009669969734343748008451660485229703894412437305277174203682606716456992590960398233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (258393797395933175503963693420671912603123432270562594646158620767522905723059571671333358066259115207243165837226265033702197140781130568069 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanH0) - ((q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanP6) / (13 : Rat))) = N3.frac (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((62795085626154358494996817740435196344584538527151009669969734343748008451660485229703894412437305277174203682606716456992590960398233 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (258393797395933175503963693420671912603123432270562594646158620767522905723059571671333358066259115207243165837226265033702197140781130568069 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (986889804658803304615489067284908555375893020484538431053122799957758514964794086751018146778438599515355992943050913122843181194187196108111873661431688337669 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanH0) + ((q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanP6) / (13 : Rat))) = N3.frac (986889804658803304615489067284908555375893020484538431053122799957758514964794086751018146778438599515355992943050913122843181194187196108111873661431688337669) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((31616571995 : Int) * 1099511627776 - (63233143989 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G030082P00AtanUp - q11EdgeS001G030082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((986889804658803304615489067284908555375893020484538431053122799957758514964794086751018146778438599515355992943050913122843181194187196108111873661431688337669 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanH0) + ((q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P00AtanUp - q11EdgeS001G030082P00AtanDown)) = N3.frac (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082P00AtanSeries.lo = N3.frac (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46903e4791a4f1aa
  have hBridge52 : q11EdgeS001G030082P00AtanSeries.hi = N3.frac (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb19a185616e647b
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanH0) - ((q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanP6) / (13 : Rat))) = q11EdgeS001G030082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanH0) + ((q11EdgeS001G030082P00AtanDown * q11EdgeS001G030082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P00AtanUp - q11EdgeS001G030082P00AtanDown)) = q11EdgeS001G030082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c53f7c1577a9ff54 : q11EdgeS001G030082P00AtanShifted.lo = N3.frac (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3434e784c1cd571d : q11EdgeS001G030082P00AtanShifted.hi = N3.frac (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P00AtanShifted_exact : atanS q11EdgeS001G030082P00AtanReduced = q11EdgeS001G030082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082P00AtanReduced q11EdgeS001G030082P00AtanRatio q11EdgeS001G030082P00AtanIndex q11EdgeS001G030082P00AtanSeries q11EdgeS001G030082P00AtanShifted
    q11EdgeS001G030082P00AtanIndex_exact q11EdgeS001G030082P00AtanRatio_exact q11EdgeS001G030082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P00AtanSeries.lo = N3.frac (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46903e4791a4f1aa
  have hBridge5 : q11EdgeS001G030082P00AtanSeries.hi = N3.frac (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_cb19a185616e647b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082P00AtanSeries.lo) = N3.frac (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082P00AtanSeries.hi) = N3.frac (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082P00AtanShifted.lo = N3.frac (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c53f7c1577a9ff54
  have hBridge17 : q11EdgeS001G030082P00AtanShifted.hi = N3.frac (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3434e784c1cd571d
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082P00AtanSeries.lo) = q11EdgeS001G030082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082P00AtanSeries.hi) = q11EdgeS001G030082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_fc8fd1fc79215094 : q11EdgeS001G030082P00AtanPositive.lo = N3.frac (495873748102298506383779250343532815463030707173689835317024535252508342935210981475242861088200260184975173659106138952096415003083610953645731701952562121677499203004937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_484be8d405b23cc1 : q11EdgeS001G030082P00AtanPositive.hi = N3.frac (495873748102596521034952867071533347350960046869165420696437469329509744208177579997018859065778146581854408275174980762068296009478983292992734210960492386145021490926701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P00AtanPositive_exact : atanP q11EdgeS001G030082P00AtanMagnitude = q11EdgeS001G030082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082P00AtanMagnitude q11EdgeS001G030082P00AtanReduced q11EdgeS001G030082P00AtanShifted q11EdgeS001G030082P00AtanPositive
    q11EdgeS001G030082P00AtanReduced_exact q11EdgeS001G030082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P00AtanMagnitude = N3.frac (431045516500714558311) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (1 : Int) * 24789517930000000000 < (431045516500714558311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 406255998570714558310 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082P00AtanShifted.lo = N3.frac (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c53f7c1577a9ff54
  have hBridge24 : q11EdgeS001G030082P00AtanShifted.hi = N3.frac (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3434e784c1cd571d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (986889804674427656109820608402973449511007817844810164757160980567808595547719072303811073707140731561188770258705846913105821341778913226386711529389670668549 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495873748102298506383779250343532815463030707173689835317024535252508342935210981475242861088200260184975173659106138952096415003083610953645731701952562121677499203004937423 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P00AtanShifted.hi) = N3.frac (495873748102298506383779250343532815463030707173689835317024535252508342935210981475242861088200260184975173659106138952096415003083610953645731701952562121677499203004937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (986889804658803105652265072416363417323849086567165726648079951624560637422656095758380740022568412588670281923532203545605486529963120157420075259961150924539 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (495873748102596521034952867071533347350960046869165420696437469329509744208177579997018859065778146581854408275174980762068296009478983292992734210960492386145021490926701361 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P00AtanShifted.lo) = N3.frac (495873748102596521034952867071533347350960046869165420696437469329509744208177579997018859065778146581854408275174980762068296009478983292992734210960492386145021490926701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082P00AtanPositive.lo = N3.frac (495873748102298506383779250343532815463030707173689835317024535252508342935210981475242861088200260184975173659106138952096415003083610953645731701952562121677499203004937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc8fd1fc79215094
  have hBridge46 : q11EdgeS001G030082P00AtanPositive.hi = N3.frac (495873748102596521034952867071533347350960046869165420696437469329509744208177579997018859065778146581854408275174980762068296009478983292992734210960492386145021490926701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_484be8d405b23cc1
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (495873748102298506383779250343532815463030707173689835317024535252508342935210981475242861088200260184975173659106138952096415003083610953645731701952562121677499203004937423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495873748102298506383779250343532815463030707173689835317024535252508342935210981475242861088200260184975173659106138952096415003083610953645731701952562121677499203004937423 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P00AtanShifted.hi) = q11EdgeS001G030082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (495873748102596521034952867071533347350960046869165420696437469329509744208177579997018859065778146581854408275174980762068296009478983292992734210960492386145021490926701361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (495873748102596521034952867071533347350960046869165420696437469329509744208177579997018859065778146581854408275174980762068296009478983292992734210960492386145021490926701361 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P00AtanShifted.lo) = q11EdgeS001G030082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082P00AtanValue_exact : atanI q11EdgeS001G030082P00AtanArgument = q11EdgeS001G030082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082P00AtanArgument q11EdgeS001G030082P00AtanMagnitude q11EdgeS001G030082P00AtanPositive q11EdgeS001G030082P00AtanValue
    q11EdgeS001G030082P00AtanMagnitude_exact q11EdgeS001G030082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P00AtanArgument = N3.frac (431045516500714558311) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (0 : Int) * 24789517930000000000 ≤ (431045516500714558311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431045516500714558311 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P00AtanPositive.lo = N3.frac (495873748102298506383779250343532815463030707173689835317024535252508342935210981475242861088200260184975173659106138952096415003083610953645731701952562121677499203004937423) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fc8fd1fc79215094
  have hBridge10 : q11EdgeS001G030082P00AtanPositive.hi = N3.frac (495873748102596521034952867071533347350960046869165420696437469329509744208177579997018859065778146581854408275174980762068296009478983292992734210960492386145021490926701361) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_484be8d405b23cc1
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1663945257115 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (495873748102298506383779250343532815463030707173689835317024535252508342935210981475242861088200260184975173659106138952096415003083610953645731701952562121677499203004937423 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 317871216209705671111029170785141199162895528679221551748879392322927740039442678030159029606297150038709509888697633372856606412620613446939647752122300408901416527748661248 rfl
  have hInt13 : (495873748102298506383779250343532815463030707173689835317024535252508342935210981475242861088200260184975173659106138952096415003083610953645731701952562121677499203004937423 : Int) * 1099511627776 < ((1663945257115 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9795183640698130077291117867301475973990340129689233678398073623495252980665244913656306635525856092094247192471129735166040967622514397698537859574237191098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G030082P00AtanPositive.lo) = N3.frac (1663945257115) 1099511627776 := root129_rdn_cert (1663945257115 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1663945257117 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (495873748102596521034952867071533347350960046869165420696437469329509744208177579997018859065778146581854408275174980762068296009478983292992734210960492386145021490926701361 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 317875390572302027311716736023681218667222682855092472593592765048967992175137673859889515418768963114764417364757824395186866101405267187966970117805367487319828135344603135 rfl
  have hInt17 : (495873748102596521034952867071533347350960046869165420696437469329509744208177579997018859065778146581854408275174980762068296009478983292992734210960492386145021490926701361 : Int) * 1099511627776 ≤ (1663945257117 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9791009278101773876603552628761456469663185953818312833684700897455000844970249083925820823054043016039339716410938712835781278837860656671215493891170112680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G030082P00AtanPositive.hi) = N3.frac (1663945257117) 1099511627776 := root129_rup_cert (1663945257117 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082P00AtanValue.lo = N3.frac (1663945257115) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G030082P00AtanValue.hi = N3.frac (1663945257117) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1663945257115 : Int) * 1099511627776 = (1663945257115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082P00AtanPositive.lo) = q11EdgeS001G030082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1663945257117 : Int) * 1099511627776 = (1663945257117 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082P00AtanPositive.hi) = q11EdgeS001G030082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082P00 : EV := ⟨⟨((-345780307269 : Rat) / 1099511627776), ((-345780307265 : Rat) / 1099511627776)⟩, ⟨((1685819632513 : Rat) / 2199023255552), ((1685819632515 : Rat) / 2199023255552)⟩, ⟨((1663945257115 : Rat) / 1099511627776), ((1663945257117 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G030082P00AtU_exact : edge q11EdgeS001G030082P00U q11EdgeS001G030082Y = q11EdgeS001G030082P00 := by
  refine q11Edge082_exact q11EdgeS001G030082P00U q11EdgeS001G030082Y q11EdgeS001G030082P00LogArgument q11EdgeS001G030082P00AtanArgument q11EdgeS001G030082P00LogValue q11EdgeS001G030082P00AtanValue q11EdgeS001G030082P00
    q11EdgeS001G030082P00LogArgument_exact q11EdgeS001G030082P00AtanArgument_exact q11EdgeS001G030082P00LogValue_exact q11EdgeS001G030082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P00U = N3.frac (431045516500714558311) (200585915790318445000) := rfl
  have hBridge5 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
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
  have hInt17 : 0 < (200585915790318445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200585915790318444999 rfl
  have hInt18 : (0 : Int) * 200585915790318445000 ≤ (431045516500714558311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 431045516500714558311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082P00LogValue.lo = N3.frac (1685819632513) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G030082P00LogValue.hi = N3.frac (1685819632515) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1685819632513 : Int) * (2199023255552 : Int) = (1685819632513 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P00LogValue.lo) = N3.frac (1685819632513) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1685819632515 : Int) * (2199023255552 : Int) = (1685819632515 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P00LogValue.hi) = N3.frac (1685819632515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082P00AtanValue.lo = N3.frac (1663945257115) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G030082P00AtanValue.hi = N3.frac (1663945257117) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1685819632513 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-513203623039 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P00LogValue.lo) - (1 : Rat)) = N3.frac (-513203623039) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (431045516500714558311 : Int) * (-513203623039 : Int) * (441093093559105389926694256640000 : Int) = (-221214120762883768557577828527129 : Int) * 200585915790318445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P00LogValue.lo) - (1 : Rat))) = N3.frac (-221214120762883768557577828527129) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (1663945257115 : Int) * (344603979343051085880229888 : Int) = (64450626227798050893671875 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082P00AtanValue.lo) = N3.frac (64450626227798050893671875) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-221214120762883768557577828527129 : Int) * 344603979343051085880229888 + (64450626227798050893671875 : Int) * 441093093559105389926694256640000) * (441093093559105389926694256640000 : Int) = (-138717319191302263413677828527129 : Int) * 441093093559105389926694256640000 * 344603979343051085880229888 := rfl
  have hBridge57 : ((q11EdgeS001G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P00AtanValue.lo)) = N3.frac (-138717319191302263413677828527129) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1685819632515 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-513203623037 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P00LogValue.hi) - (1 : Rat)) = N3.frac (-513203623037) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (431045516500714558311 : Int) * (-513203623037 : Int) * (441093093559105389926694256640000 : Int) = (-221214120762021677524576399410507 : Int) * 200585915790318445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P00LogValue.hi) - (1 : Rat))) = N3.frac (-221214120762021677524576399410507) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (1663945257117 : Int) * (344603979343051085880229888 : Int) = (64450626227875518137203125 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082P00AtanValue.hi) = N3.frac (64450626227875518137203125) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-221214120762021677524576399410507 : Int) * 344603979343051085880229888 + (64450626227875518137203125 : Int) * 441093093559105389926694256640000) * (441093093559105389926694256640000 : Int) = (-138717319190341014308956399410507 : Int) * 441093093559105389926694256640000 * 344603979343051085880229888 := rfl
  have hBridge77 : ((q11EdgeS001G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P00AtanValue.hi)) = N3.frac (-138717319190341014308956399410507) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441093093559105389926694256640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-345780307269 : Int) * 441093093559105389926694256640000 ≤ (-138717319191302263413677828527129 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 349510954400357739692128150224896 rfl
  have hInt80 : (-138717319191302263413677828527129 : Int) * 1099511627776 < ((-345780307269 : Int)+1) * 441093093559105389926694256640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91582139158747650234566106415103 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P00AtanValue.lo))) = N3.frac (-345780307269) 1099511627776 := root129_rdn_cert (-345780307269 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441093093559105389926694256640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-345780307265 : Int)-1) * 441093093559105389926694256640000 < (-138717319190341014308956399410507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83136241553522784958102338797567 rfl
  have hInt84 : (-138717319190341014308956399410507 : Int) * 1099511627776 ≤ (-345780307265 : Int) * 441093093559105389926694256640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357956852005582604968591917842432 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P00AtanValue.hi))) = N3.frac (-345780307265) 1099511627776 := root129_rup_cert (-345780307265 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082P00.g.lo = N3.frac (-345780307269) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-345780307269 : Int) * 1099511627776 = (-345780307269 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P00AtanValue.lo))) = q11EdgeS001G030082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082P00.g.hi = N3.frac (-345780307265) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-345780307265 : Int) * 1099511627776 = (-345780307265 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P00AtanValue.hi))) = q11EdgeS001G030082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082P00.l.lo = N3.frac (1685819632513) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1685819632513 : Int) * 2199023255552 = (1685819632513 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P00LogValue.lo) = q11EdgeS001G030082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082P00.l.hi = N3.frac (1685819632515) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1685819632515 : Int) * 2199023255552 = (1685819632515 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P00LogValue.hi) = q11EdgeS001G030082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082P00.a.lo = N3.frac (1663945257115) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1663945257115 : Int) * 1099511627776 = (1663945257115 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G030082P00AtanValue.lo = q11EdgeS001G030082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082P00.a.hi = N3.frac (1663945257117) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1663945257117 : Int) * 1099511627776 = (1663945257117 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G030082P00AtanValue.hi = q11EdgeS001G030082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082P00_exact : edge (q11EdgeS001G030082X - pinnedEdge 0) q11EdgeS001G030082Y = q11EdgeS001G030082P00 := by
  rw [q11EdgeS001G030082P00U_exact]
  exact q11EdgeS001G030082P00AtU_exact

end Li2Lean.P0.Q11Data
end
