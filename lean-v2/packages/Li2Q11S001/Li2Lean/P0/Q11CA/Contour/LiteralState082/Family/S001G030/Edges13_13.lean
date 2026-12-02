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
def q11EdgeS001G030082F04U : Rat := ((1383828616504727172061 : Rat) / 200585915790318445000)
def q11EdgeS001G030082F04LogArgument : Rat := ((1915596160056589055681184513368694298987721 : Rat) / 40234709613440722488007594507218025000000)
def q11EdgeS001G030082F04AtanArgument : Rat := ((1383828616504727172061 : Rat) / 24789517930000000000)
theorem q11EdgeS001G030082F04U_exact : q11EdgeS001G030082X + frequencyEdge 4 = q11EdgeS001G030082F04U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 2 + (9 : Int) * 200585915790318445000) * (200585915790318445000 : Int) = (1383828616504727172061 : Int) * 200585915790318445000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G030082X + frequencyEdge 4) = N3.frac (1383828616504727172061) (200585915790318445000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082F04U = N3.frac (1383828616504727172061) (200585915790318445000) := rfl
  have hInt9 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1383828616504727172061 : Int) * 200585915790318445000 = (1383828616504727172061 : Int) * 200585915790318445000 := rfl
  have hBridge12 : (q11EdgeS001G030082X + frequencyEdge 4) = q11EdgeS001G030082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082F04LogArgument_exact : q11EdgeS001G030082F04U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082F04LogArgument := by
  have hBridge1 : q11EdgeS001G030082F04U = N3.frac (1383828616504727172061) (200585915790318445000) := rfl
  have hInt2 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1383828616504727172061 : Int) * (1383828616504727172061 : Int) * (40234709613440722488007594507218025000000 : Int) = (1914981639857387264196284513368694298987721 : Int) * 200585915790318445000 * 200585915790318445000 := rfl
  have hBridge6 : (q11EdgeS001G030082F04U * q11EdgeS001G030082F04U) = N3.frac (1914981639857387264196284513368694298987721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04U ^ 2) = (q11EdgeS001G030082F04U * q11EdgeS001G030082F04U) := pow_two q11EdgeS001G030082F04U
  have hBridge8 : (q11EdgeS001G030082F04U ^ 2) = N3.frac (1914981639857387264196284513368694298987721) (40234709613440722488007594507218025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1914981639857387264196284513368694298987721 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 40234709613440722488007594507218025000000) * (40234709613440722488007594507218025000000 : Int) = (1915596160056589055681184513368694298987721 : Int) * 40234709613440722488007594507218025000000 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082F04U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (1915596160056589055681184513368694298987721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082F04LogArgument = N3.frac (1915596160056589055681184513368694298987721) (40234709613440722488007594507218025000000) := rfl
  have hInt23 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1915596160056589055681184513368694298987721 : Int) * 40234709613440722488007594507218025000000 = (1915596160056589055681184513368694298987721 : Int) * 40234709613440722488007594507218025000000 := rfl
  have hBridge26 : ((q11EdgeS001G030082F04U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082F04AtanArgument_exact : q11EdgeS001G030082F04U / q11EdgeS001G030082Y = q11EdgeS001G030082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G030082F04U = N3.frac (1383828616504727172061) (200585915790318445000) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1383828616504727172061 : Int) * 40117183158063689 * (24789517930000000000 : Int) = (1383828616504727172061 : Int) * 200585915790318445000 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082F04U / q11EdgeS001G030082Y) = N3.frac (1383828616504727172061) (24789517930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082F04AtanArgument = N3.frac (1383828616504727172061) (24789517930000000000) := rfl
  have hInt10 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1383828616504727172061 : Int) * 24789517930000000000 = (1383828616504727172061 : Int) * 24789517930000000000 := rfl
  have hBridge13 : (q11EdgeS001G030082F04U / q11EdgeS001G030082Y) = q11EdgeS001G030082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082F04LogK : Int := 6
def q11EdgeS001G030082F04LogDown : Rat := ((102242851245 : Rat) / 137438953472)
def q11EdgeS001G030082F04LogUp : Rat := ((817942809961 : Rat) / 1099511627776)
def q11EdgeS001G030082F04LogY : Rat := ((-35196102227 : Rat) / 239681804717)
theorem q11EdgeS001G030082F04LogK_exact : logRed q11EdgeS001G030082F04LogArgument = q11EdgeS001G030082F04LogK := by
  have hBridge1 : q11EdgeS001G030082F04LogArgument = N3.frac (1915596160056589055681184513368694298987721) (40234709613440722488007594507218025000000) := rfl
  have hInt2 : (40234709613440722488007594507218025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-174463011574235054467020309791080477319 : Int) * 1915596160056589055681184513368694298987721 + (8306277794828934159924969117583885564928 : Int) * 40234709613440722488007594507218025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082F04LogArgument.num = (1915596160056589055681184513368694298987721 : Int) ∧ q11EdgeS001G030082F04LogArgument.den = (40234709613440722488007594507218025000000 : Nat) := N3.canonical hInt2 (-174463011574235054467020309791080477319) (8306277794828934159924969117583885564928) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1915596160056589055681184513368694298987721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1915596160056589055681184513368694298987721 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1915596160056589055681184513368694298987721 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40234709613440722488007594507218025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40234709613440722488007594507218025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40234709613440722488007594507218025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2575021415260206239232486048461953600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1915596160056589055681184513368694298987721 : Int) * 1 * (2575021415260206239232486048461953600000000 : Int) = (1915596160056589055681184513368694298987721 : Int) * 40234709613440722488007594507218025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082F04LogArgument / pow2z (6 : Int)) = N3.frac (1915596160056589055681184513368694298987721) (2575021415260206239232486048461953600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2575021415260206239232486048461953600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2575021415260206239232486048461953599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1915596160056589055681184513368694298987721 : Int) * 3 ≤ (4 : Int) * 2575021415260206239232486048461953600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4553297180871057789886390653741731503036837 rfl
  have hBridge42 : (q11EdgeS001G030082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2575021415260206239232486048461953600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2575021415260206239232486048461953599999999 rfl
  have hInt45 : (2 : Int) * 2575021415260206239232486048461953600000000 ≤ (1915596160056589055681184513368694298987721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596745649649354688578581443182175696963163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G030082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 134 = 6 := rfl
  have he : (Nat.log2 q11EdgeS001G030082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1915596160056589055681184513368694298987721 : Int) - (Nat.log2 40234709613440722488007594507218025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G030082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS001G030082F04LogDown_exact : rdn (q11EdgeS001G030082F04LogArgument / pow2z q11EdgeS001G030082F04LogK) = q11EdgeS001G030082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G030082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G030082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F04LogArgument = N3.frac (1915596160056589055681184513368694298987721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2575021415260206239232486048461953600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1915596160056589055681184513368694298987721 : Int) * 1 * (2575021415260206239232486048461953600000000 : Int) = (1915596160056589055681184513368694298987721 : Int) * 40234709613440722488007594507218025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F04LogArgument / pow2z q11EdgeS001G030082F04LogK) = N3.frac (1915596160056589055681184513368694298987721) (2575021415260206239232486048461953600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2575021415260206239232486048461953600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (817942809960 : Int) * 2575021415260206239232486048461953600000000 ≤ (1915596160056589055681184513368694298987721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166148999382252594348438184582489746538496 rfl
  have hInt18 : (1915596160056589055681184513368694298987721 : Int) * 1099511627776 < ((817942809960 : Int)+1) * 2575021415260206239232486048461953600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2408872415877953644884047863879463853461503 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082F04LogArgument / pow2z q11EdgeS001G030082F04LogK)) = N3.frac (817942809960) 1099511627776 := root129_rdn_cert (817942809960 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082F04LogDown = N3.frac (102242851245) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817942809960 : Int) * 137438953472 = (102242851245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082F04LogArgument / pow2z q11EdgeS001G030082F04LogK)) = q11EdgeS001G030082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082F04LogUp_exact : rup (q11EdgeS001G030082F04LogArgument / pow2z q11EdgeS001G030082F04LogK) = q11EdgeS001G030082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G030082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G030082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F04LogArgument = N3.frac (1915596160056589055681184513368694298987721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2575021415260206239232486048461953600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1915596160056589055681184513368694298987721 : Int) * 1 * (2575021415260206239232486048461953600000000 : Int) = (1915596160056589055681184513368694298987721 : Int) * 40234709613440722488007594507218025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F04LogArgument / pow2z q11EdgeS001G030082F04LogK) = N3.frac (1915596160056589055681184513368694298987721) (2575021415260206239232486048461953600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2575021415260206239232486048461953600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((817942809961 : Int)-1) * 2575021415260206239232486048461953600000000 < (1915596160056589055681184513368694298987721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166148999382252594348438184582489746538495 rfl
  have hInt18 : (1915596160056589055681184513368694298987721 : Int) * 1099511627776 ≤ (817942809961 : Int) * 2575021415260206239232486048461953600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2408872415877953644884047863879463853461504 rfl
  have hBridge19 : (rup (q11EdgeS001G030082F04LogArgument / pow2z q11EdgeS001G030082F04LogK)) = N3.frac (817942809961) 1099511627776 := root129_rup_cert (817942809961 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082F04LogUp = N3.frac (817942809961) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (817942809961 : Int) * 1099511627776 = (817942809961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082F04LogArgument / pow2z q11EdgeS001G030082F04LogK)) = q11EdgeS001G030082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082F04LogY_exact : logCoordinate q11EdgeS001G030082F04LogDown = q11EdgeS001G030082F04LogY := by
  have hBridge1 : q11EdgeS001G030082F04LogDown = N3.frac (102242851245) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((102242851245 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-35196102227 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082F04LogDown - (1 : Rat)) = N3.frac (-35196102227) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((102242851245 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (239681804717 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082F04LogDown + (1 : Rat)) = N3.frac (239681804717) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-35196102227 : Int) * 137438953472 * (239681804717 : Int) = (-35196102227 : Int) * 137438953472 * (239681804717 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082F04LogDown - (1 : Rat)) / (q11EdgeS001G030082F04LogDown + (1 : Rat))) = N3.frac (-35196102227) (239681804717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082F04LogDown = ((q11EdgeS001G030082F04LogDown - (1 : Rat)) / (q11EdgeS001G030082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082F04LogDown = N3.frac (-35196102227) (239681804717) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hInt23 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-35196102227 : Int) * 239681804717 = (-35196102227 : Int) * 239681804717 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082F04LogDown = q11EdgeS001G030082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082F04LogH0 : Rat := ((198523722546821949889840196834374639675686225910874915058026367163261878585748951778375844151218545060793197070435812 : Rat) / 197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435)
def q11EdgeS001G030082F04LogH1 : Rat := ((1158616266135791766039087210322507207594922672806688596216228611054401736629886954380907449513 : Rat) / 3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915)
def q11EdgeS001G030082F04LogH2 : Rat := ((12131139381546314274565664795293891756623658970360163780950278033240352 : Rat) / 59720158330444100029709210296917456196501289192559150136606138562315235)
def q11EdgeS001G030082F04LogH3 : Rat := ((30208735801023646868184106145940986580429709309 : Rat) / 207912602148585727582285415329414746413868799023)
def q11EdgeS001G030082F04LogH4 : Rat := ((58460903013103660653340 : Rat) / 517026307611583111050801)
def q11EdgeS001G030082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082F04LogP1 : Rat := ((1238765611973434359529 : Rat) / 57447367512398123450089)
def q11EdgeS001G030082F04LogP2 : Rat := ((1534540241407917340248245166749634433101841 : Rat) / 3300200034104535358448974846498646768474107921)
def q11EdgeS001G030082F04LogP3 : Rat := ((1900935681245540421296505377000731490309140892671226590665792889 : Rat) / 189587804223632063586378445387039543480956473627171905195575043054969)
def q11EdgeS001G030082F04LogP4 : Rat := ((2354813752500269228391638832497341035506355242028537664777196611193130529592677589281 : Rat) / 10891320265103576343025945592526013349369522763712190026921510553346380921204476976754942241)
def q11EdgeS001G030082F04LogP5 : Rat := ((2917062299199455405348247724369377293415137328268152902977438483384631465194521084610229706060941950608649 : Rat) / 625677677964634508923327752529776580494787087506155982786577710162819995788684387239995780512478320252468841309449)
def q11EdgeS001G030082F04LogP6 : Rat := ((3613556464232446857000888801988559857340865380137125716954559949962561252202031983712903386076378531202257857502717191042966321 : Rat) / 35943535510338239728671007411627526444546761666089183763495514343364118470505971659409428427263945774063440413407452357842978080355590961)
theorem q11EdgeS001G030082F04LogH6_exact : hsum (q11EdgeS001G030082F04LogY ^ 2) 6 0 = q11EdgeS001G030082F04LogH6 := by
  have hBridge1 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hInt2 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35196102227 : Int) * (-35196102227 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 239681804717 * 239681804717 := rfl
  have hBridge6 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04LogY ^ 2) = (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) := pow_two q11EdgeS001G030082F04LogY
  have hBridge8 : (q11EdgeS001G030082F04LogY ^ 2) = N3.frac (1238765611973434359529) (57447367512398123450089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082F04LogH5_exact : hsum (q11EdgeS001G030082F04LogY ^ 2) 5 1 = q11EdgeS001G030082F04LogH5 := by
  have hBridge1 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hInt2 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35196102227 : Int) * (-35196102227 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 239681804717 * 239681804717 := rfl
  have hBridge6 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04LogY ^ 2) = (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) := pow_two q11EdgeS001G030082F04LogY
  have hBridge8 : (q11EdgeS001G030082F04LogY ^ 2) = N3.frac (1238765611973434359529) (57447367512398123450089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1238765611973434359529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 57447367512398123450089 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH6)) = q11EdgeS001G030082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F04LogY ^ 2) 5 0 q11EdgeS001G030082F04LogH6 q11EdgeS001G030082F04LogH5 q11EdgeS001G030082F04LogH6_exact hBridge32
theorem q11EdgeS001G030082F04LogH4_exact : hsum (q11EdgeS001G030082F04LogY ^ 2) 4 2 = q11EdgeS001G030082F04LogH4 := by
  have hBridge1 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hInt2 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35196102227 : Int) * (-35196102227 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 239681804717 * 239681804717 := rfl
  have hBridge6 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04LogY ^ 2) = (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) := pow_two q11EdgeS001G030082F04LogY
  have hBridge8 : (q11EdgeS001G030082F04LogY ^ 2) = N3.frac (1238765611973434359529) (57447367512398123450089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F04LogH4 = N3.frac (58460903013103660653340) (517026307611583111050801) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1238765611973434359529 : Int) * (1 : Int) * (57447367512398123450089 : Int) = (112615055633948578139 : Int) * 57447367512398123450089 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH5) = N3.frac (112615055633948578139) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (517026307611583111050801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57447367512398123450089 + (112615055633948578139 : Int) * 9) * (517026307611583111050801 : Int) = (58460903013103660653340 : Int) * 9 * 57447367512398123450089 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH5)) = N3.frac (58460903013103660653340) (517026307611583111050801) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (517026307611583111050801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (517026307611583111050801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58460903013103660653340 : Int) * 517026307611583111050801 = (58460903013103660653340 : Int) * 517026307611583111050801 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH5)) = q11EdgeS001G030082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F04LogY ^ 2) 4 1 q11EdgeS001G030082F04LogH5 q11EdgeS001G030082F04LogH4 q11EdgeS001G030082F04LogH5_exact hBridge32
theorem q11EdgeS001G030082F04LogH3_exact : hsum (q11EdgeS001G030082F04LogY ^ 2) 3 3 = q11EdgeS001G030082F04LogH3 := by
  have hBridge1 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hInt2 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35196102227 : Int) * (-35196102227 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 239681804717 * 239681804717 := rfl
  have hBridge6 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04LogY ^ 2) = (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) := pow_two q11EdgeS001G030082F04LogY
  have hBridge8 : (q11EdgeS001G030082F04LogY ^ 2) = N3.frac (1238765611973434359529) (57447367512398123450089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F04LogH3 = N3.frac (30208735801023646868184106145940986580429709309) (207912602148585727582285415329414746413868799023) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F04LogH4 = N3.frac (58460903013103660653340) (517026307611583111050801) := rfl
  have hInt19 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (517026307611583111050801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29701800306940818226040773618487820916266971289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1238765611973434359529 : Int) * (58460903013103660653340 : Int) * (29701800306940818226040773618487820916266971289 : Int) = (72419356297546948877618932493309380594676860 : Int) * 57447367512398123450089 * 517026307611583111050801 := rfl
  have hBridge23 : ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH4) = N3.frac (72419356297546948877618932493309380594676860) (29701800306940818226040773618487820916266971289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29701800306940818226040773618487820916266971289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (207912602148585727582285415329414746413868799023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 29701800306940818226040773618487820916266971289 + (72419356297546948877618932493309380594676860 : Int) * 7) * (207912602148585727582285415329414746413868799023 : Int) = (30208735801023646868184106145940986580429709309 : Int) * 7 * 29701800306940818226040773618487820916266971289 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH4)) = N3.frac (30208735801023646868184106145940986580429709309) (207912602148585727582285415329414746413868799023) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (207912602148585727582285415329414746413868799023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (207912602148585727582285415329414746413868799023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30208735801023646868184106145940986580429709309 : Int) * 207912602148585727582285415329414746413868799023 = (30208735801023646868184106145940986580429709309 : Int) * 207912602148585727582285415329414746413868799023 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH4)) = q11EdgeS001G030082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F04LogY ^ 2) 3 2 q11EdgeS001G030082F04LogH4 q11EdgeS001G030082F04LogH3 q11EdgeS001G030082F04LogH4_exact hBridge32
theorem q11EdgeS001G030082F04LogH2_exact : hsum (q11EdgeS001G030082F04LogY ^ 2) 2 4 = q11EdgeS001G030082F04LogH2 := by
  have hBridge1 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hInt2 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35196102227 : Int) * (-35196102227 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 239681804717 * 239681804717 := rfl
  have hBridge6 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04LogY ^ 2) = (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) := pow_two q11EdgeS001G030082F04LogY
  have hBridge8 : (q11EdgeS001G030082F04LogY ^ 2) = N3.frac (1238765611973434359529) (57447367512398123450089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F04LogH2 = N3.frac (12131139381546314274565664795293891756623658970360163780950278033240352) (59720158330444100029709210296917456196501289192559150136606138562315235) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F04LogH3 = N3.frac (30208735801023646868184106145940986580429709309) (207912602148585727582285415329414746413868799023) := rfl
  have hInt19 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (207912602148585727582285415329414746413868799023 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11944031666088820005941842059383491239300257838511830027321227712463047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1238765611973434359529 : Int) * (30208735801023646868184106145940986580429709309 : Int) * (11944031666088820005941842059383491239300257838511830027321227712463047 : Int) = (37421543091498853724764547182080103464680226369666750725810064155461 : Int) * 57447367512398123450089 * 207912602148585727582285415329414746413868799023 := rfl
  have hBridge23 : ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH3) = N3.frac (37421543091498853724764547182080103464680226369666750725810064155461) (11944031666088820005941842059383491239300257838511830027321227712463047) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11944031666088820005941842059383491239300257838511830027321227712463047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59720158330444100029709210296917456196501289192559150136606138562315235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11944031666088820005941842059383491239300257838511830027321227712463047 + (37421543091498853724764547182080103464680226369666750725810064155461 : Int) * 5) * (59720158330444100029709210296917456196501289192559150136606138562315235 : Int) = (12131139381546314274565664795293891756623658970360163780950278033240352 : Int) * 5 * 11944031666088820005941842059383491239300257838511830027321227712463047 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH3)) = N3.frac (12131139381546314274565664795293891756623658970360163780950278033240352) (59720158330444100029709210296917456196501289192559150136606138562315235) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59720158330444100029709210296917456196501289192559150136606138562315235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59720158330444100029709210296917456196501289192559150136606138562315235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12131139381546314274565664795293891756623658970360163780950278033240352 : Int) * 59720158330444100029709210296917456196501289192559150136606138562315235 = (12131139381546314274565664795293891756623658970360163780950278033240352 : Int) * 59720158330444100029709210296917456196501289192559150136606138562315235 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH3)) = q11EdgeS001G030082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F04LogY ^ 2) 2 3 q11EdgeS001G030082F04LogH3 q11EdgeS001G030082F04LogH2 q11EdgeS001G030082F04LogH3_exact hBridge32
theorem q11EdgeS001G030082F04LogH1_exact : hsum (q11EdgeS001G030082F04LogY ^ 2) 1 5 = q11EdgeS001G030082F04LogH1 := by
  have hBridge1 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hInt2 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35196102227 : Int) * (-35196102227 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 239681804717 * 239681804717 := rfl
  have hBridge6 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04LogY ^ 2) = (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) := pow_two q11EdgeS001G030082F04LogY
  have hBridge8 : (q11EdgeS001G030082F04LogY ^ 2) = N3.frac (1238765611973434359529) (57447367512398123450089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F04LogH1 = N3.frac (1158616266135791766039087210322507207594922672806688596216228611054401736629886954380907449513) (3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F04LogH2 = N3.frac (12131139381546314274565664795293891756623658970360163780950278033240352) (59720158330444100029709210296917456196501289192559150136606138562315235) := rfl
  have hInt19 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59720158330444100029709210296917456196501289192559150136606138562315235 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1238765611973434359529 : Int) * (12131139381546314274565664795293891756623658970360163780950278033240352 : Int) * (3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915 : Int) = (15027638299916250021362923107275805911122782616908643389470002953031739903416871821638514208 : Int) * 57447367512398123450089 * 59720158330444100029709210296917456196501289192559150136606138562315235 := rfl
  have hBridge23 : ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH2) = N3.frac (15027638299916250021362923107275805911122782616908643389470002953031739903416871821638514208) (3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915 + (15027638299916250021362923107275805911122782616908643389470002953031739903416871821638514208 : Int) * 3) * (3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915 : Int) = (1158616266135791766039087210322507207594922672806688596216228611054401736629886954380907449513 : Int) * 3 * 3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH2)) = N3.frac (1158616266135791766039087210322507207594922672806688596216228611054401736629886954380907449513) (3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1158616266135791766039087210322507207594922672806688596216228611054401736629886954380907449513 : Int) * 3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915 = (1158616266135791766039087210322507207594922672806688596216228611054401736629886954380907449513 : Int) * 3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH2)) = q11EdgeS001G030082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F04LogY ^ 2) 1 4 q11EdgeS001G030082F04LogH2 q11EdgeS001G030082F04LogH1 q11EdgeS001G030082F04LogH2_exact hBridge32
theorem q11EdgeS001G030082F04LogH0_exact : hsum (q11EdgeS001G030082F04LogY ^ 2) 0 6 = q11EdgeS001G030082F04LogH0 := by
  have hBridge1 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hInt2 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-35196102227 : Int) * (-35196102227 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 239681804717 * 239681804717 := rfl
  have hBridge6 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04LogY ^ 2) = (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) := pow_two q11EdgeS001G030082F04LogY
  have hBridge8 : (q11EdgeS001G030082F04LogY ^ 2) = N3.frac (1238765611973434359529) (57447367512398123450089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082F04LogH0 = N3.frac (198523722546821949889840196834374639675686225910874915058026367163261878585748951778375844151218545060793197070435812) (197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082F04LogH1 = N3.frac (1158616266135791766039087210322507207594922672806688596216228611054401736629886954380907449513) (3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915) := rfl
  have hInt19 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1238765611973434359529 : Int) * (1158616266135791766039087210322507207594922672806688596216228611054401736629886954380907449513 : Int) * (197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435 : Int) = (1435253987962079578991954787495016819828293346435780480254388461973579912313369797777173289787874181265512057959377 : Int) * 57447367512398123450089 * 3430765883507626548053172861645694205051399670569339858480275824304109990179410247677806805915 := rfl
  have hBridge23 : ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH1) = N3.frac (1435253987962079578991954787495016819828293346435780480254388461973579912313369797777173289787874181265512057959377) (197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435 + (1435253987962079578991954787495016819828293346435780480254388461973579912313369797777173289787874181265512057959377 : Int) * 1) * (197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435 : Int) = (198523722546821949889840196834374639675686225910874915058026367163261878585748951778375844151218545060793197070435812 : Int) * 1 * 197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH1)) = N3.frac (198523722546821949889840196834374639675686225910874915058026367163261878585748951778375844151218545060793197070435812) (197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (198523722546821949889840196834374639675686225910874915058026367163261878585748951778375844151218545060793197070435812 : Int) * 197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435 = (198523722546821949889840196834374639675686225910874915058026367163261878585748951778375844151218545060793197070435812 : Int) * 197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082F04LogY ^ 2) * q11EdgeS001G030082F04LogH1)) = q11EdgeS001G030082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082F04LogY ^ 2) 0 5 q11EdgeS001G030082F04LogH1 q11EdgeS001G030082F04LogH0 q11EdgeS001G030082F04LogH1_exact hBridge32
theorem q11EdgeS001G030082F04LogP0_exact : (q11EdgeS001G030082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082F04LogP0 := by
  have hBridge1 : q11EdgeS001G030082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082F04LogP1_exact : (q11EdgeS001G030082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082F04LogP1 := by
  have hBridge1 : q11EdgeS001G030082F04LogP1 = N3.frac (1238765611973434359529) (57447367512398123450089) := rfl
  have hBridge2 : q11EdgeS001G030082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hInt4 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35196102227 : Int) * (-35196102227 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 239681804717 * 239681804717 := rfl
  have hBridge8 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F04LogY ^ 2) = (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) := pow_two q11EdgeS001G030082F04LogY
  have hBridge10 : (q11EdgeS001G030082F04LogY ^ 2) = N3.frac (1238765611973434359529) (57447367512398123450089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1238765611973434359529 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 1 * 57447367512398123450089 := rfl
  have hBridge15 : (q11EdgeS001G030082F04LogP0 * (q11EdgeS001G030082F04LogY ^ 2)) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1238765611973434359529 : Int) * 57447367512398123450089 = (1238765611973434359529 : Int) * 57447367512398123450089 := rfl
  have hBridge19 : (q11EdgeS001G030082F04LogP0 * (q11EdgeS001G030082F04LogY ^ 2)) = q11EdgeS001G030082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F04LogY ^ 2) 0 q11EdgeS001G030082F04LogP0 q11EdgeS001G030082F04LogP1 q11EdgeS001G030082F04LogP0_exact hBridge19
theorem q11EdgeS001G030082F04LogP2_exact : (q11EdgeS001G030082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082F04LogP2 := by
  have hBridge1 : q11EdgeS001G030082F04LogP2 = N3.frac (1534540241407917340248245166749634433101841) (3300200034104535358448974846498646768474107921) := rfl
  have hBridge2 : q11EdgeS001G030082F04LogP1 = N3.frac (1238765611973434359529) (57447367512398123450089) := rfl
  have hBridge3 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hInt4 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35196102227 : Int) * (-35196102227 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 239681804717 * 239681804717 := rfl
  have hBridge8 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F04LogY ^ 2) = (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) := pow_two q11EdgeS001G030082F04LogY
  have hBridge10 : (q11EdgeS001G030082F04LogY ^ 2) = N3.frac (1238765611973434359529) (57447367512398123450089) := hBridge9.trans hBridge8
  have hInt11 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3300200034104535358448974846498646768474107921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1238765611973434359529 : Int) * (1238765611973434359529 : Int) * (3300200034104535358448974846498646768474107921 : Int) = (1534540241407917340248245166749634433101841 : Int) * 57447367512398123450089 * 57447367512398123450089 := rfl
  have hBridge15 : (q11EdgeS001G030082F04LogP1 * (q11EdgeS001G030082F04LogY ^ 2)) = N3.frac (1534540241407917340248245166749634433101841) (3300200034104535358448974846498646768474107921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3300200034104535358448974846498646768474107921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3300200034104535358448974846498646768474107921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1534540241407917340248245166749634433101841 : Int) * 3300200034104535358448974846498646768474107921 = (1534540241407917340248245166749634433101841 : Int) * 3300200034104535358448974846498646768474107921 := rfl
  have hBridge19 : (q11EdgeS001G030082F04LogP1 * (q11EdgeS001G030082F04LogY ^ 2)) = q11EdgeS001G030082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F04LogY ^ 2) 1 q11EdgeS001G030082F04LogP1 q11EdgeS001G030082F04LogP2 q11EdgeS001G030082F04LogP1_exact hBridge19
theorem q11EdgeS001G030082F04LogP3_exact : (q11EdgeS001G030082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082F04LogP3 := by
  have hBridge1 : q11EdgeS001G030082F04LogP3 = N3.frac (1900935681245540421296505377000731490309140892671226590665792889) (189587804223632063586378445387039543480956473627171905195575043054969) := rfl
  have hBridge2 : q11EdgeS001G030082F04LogP2 = N3.frac (1534540241407917340248245166749634433101841) (3300200034104535358448974846498646768474107921) := rfl
  have hBridge3 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hInt4 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35196102227 : Int) * (-35196102227 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 239681804717 * 239681804717 := rfl
  have hBridge8 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F04LogY ^ 2) = (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) := pow_two q11EdgeS001G030082F04LogY
  have hBridge10 : (q11EdgeS001G030082F04LogY ^ 2) = N3.frac (1238765611973434359529) (57447367512398123450089) := hBridge9.trans hBridge8
  have hInt11 : (3300200034104535358448974846498646768474107921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (189587804223632063586378445387039543480956473627171905195575043054969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1534540241407917340248245166749634433101841 : Int) * (1238765611973434359529 : Int) * (189587804223632063586378445387039543480956473627171905195575043054969 : Int) = (1900935681245540421296505377000731490309140892671226590665792889 : Int) * 3300200034104535358448974846498646768474107921 * 57447367512398123450089 := rfl
  have hBridge15 : (q11EdgeS001G030082F04LogP2 * (q11EdgeS001G030082F04LogY ^ 2)) = N3.frac (1900935681245540421296505377000731490309140892671226590665792889) (189587804223632063586378445387039543480956473627171905195575043054969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (189587804223632063586378445387039543480956473627171905195575043054969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (189587804223632063586378445387039543480956473627171905195575043054969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1900935681245540421296505377000731490309140892671226590665792889 : Int) * 189587804223632063586378445387039543480956473627171905195575043054969 = (1900935681245540421296505377000731490309140892671226590665792889 : Int) * 189587804223632063586378445387039543480956473627171905195575043054969 := rfl
  have hBridge19 : (q11EdgeS001G030082F04LogP2 * (q11EdgeS001G030082F04LogY ^ 2)) = q11EdgeS001G030082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F04LogY ^ 2) 2 q11EdgeS001G030082F04LogP2 q11EdgeS001G030082F04LogP3 q11EdgeS001G030082F04LogP2_exact hBridge19
theorem q11EdgeS001G030082F04LogP4_exact : (q11EdgeS001G030082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082F04LogP4 := by
  have hBridge1 : q11EdgeS001G030082F04LogP4 = N3.frac (2354813752500269228391638832497341035506355242028537664777196611193130529592677589281) (10891320265103576343025945592526013349369522763712190026921510553346380921204476976754942241) := rfl
  have hBridge2 : q11EdgeS001G030082F04LogP3 = N3.frac (1900935681245540421296505377000731490309140892671226590665792889) (189587804223632063586378445387039543480956473627171905195575043054969) := rfl
  have hBridge3 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hInt4 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35196102227 : Int) * (-35196102227 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 239681804717 * 239681804717 := rfl
  have hBridge8 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F04LogY ^ 2) = (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) := pow_two q11EdgeS001G030082F04LogY
  have hBridge10 : (q11EdgeS001G030082F04LogY ^ 2) = N3.frac (1238765611973434359529) (57447367512398123450089) := hBridge9.trans hBridge8
  have hInt11 : (189587804223632063586378445387039543480956473627171905195575043054969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10891320265103576343025945592526013349369522763712190026921510553346380921204476976754942241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1900935681245540421296505377000731490309140892671226590665792889 : Int) * (1238765611973434359529 : Int) * (10891320265103576343025945592526013349369522763712190026921510553346380921204476976754942241 : Int) = (2354813752500269228391638832497341035506355242028537664777196611193130529592677589281 : Int) * 189587804223632063586378445387039543480956473627171905195575043054969 * 57447367512398123450089 := rfl
  have hBridge15 : (q11EdgeS001G030082F04LogP3 * (q11EdgeS001G030082F04LogY ^ 2)) = N3.frac (2354813752500269228391638832497341035506355242028537664777196611193130529592677589281) (10891320265103576343025945592526013349369522763712190026921510553346380921204476976754942241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10891320265103576343025945592526013349369522763712190026921510553346380921204476976754942241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10891320265103576343025945592526013349369522763712190026921510553346380921204476976754942241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2354813752500269228391638832497341035506355242028537664777196611193130529592677589281 : Int) * 10891320265103576343025945592526013349369522763712190026921510553346380921204476976754942241 = (2354813752500269228391638832497341035506355242028537664777196611193130529592677589281 : Int) * 10891320265103576343025945592526013349369522763712190026921510553346380921204476976754942241 := rfl
  have hBridge19 : (q11EdgeS001G030082F04LogP3 * (q11EdgeS001G030082F04LogY ^ 2)) = q11EdgeS001G030082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F04LogY ^ 2) 3 q11EdgeS001G030082F04LogP3 q11EdgeS001G030082F04LogP4 q11EdgeS001G030082F04LogP3_exact hBridge19
theorem q11EdgeS001G030082F04LogP5_exact : (q11EdgeS001G030082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082F04LogP5 := by
  have hBridge1 : q11EdgeS001G030082F04LogP5 = N3.frac (2917062299199455405348247724369377293415137328268152902977438483384631465194521084610229706060941950608649) (625677677964634508923327752529776580494787087506155982786577710162819995788684387239995780512478320252468841309449) := rfl
  have hBridge2 : q11EdgeS001G030082F04LogP4 = N3.frac (2354813752500269228391638832497341035506355242028537664777196611193130529592677589281) (10891320265103576343025945592526013349369522763712190026921510553346380921204476976754942241) := rfl
  have hBridge3 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hInt4 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35196102227 : Int) * (-35196102227 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 239681804717 * 239681804717 := rfl
  have hBridge8 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F04LogY ^ 2) = (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) := pow_two q11EdgeS001G030082F04LogY
  have hBridge10 : (q11EdgeS001G030082F04LogY ^ 2) = N3.frac (1238765611973434359529) (57447367512398123450089) := hBridge9.trans hBridge8
  have hInt11 : (10891320265103576343025945592526013349369522763712190026921510553346380921204476976754942241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (625677677964634508923327752529776580494787087506155982786577710162819995788684387239995780512478320252468841309449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2354813752500269228391638832497341035506355242028537664777196611193130529592677589281 : Int) * (1238765611973434359529 : Int) * (625677677964634508923327752529776580494787087506155982786577710162819995788684387239995780512478320252468841309449 : Int) = (2917062299199455405348247724369377293415137328268152902977438483384631465194521084610229706060941950608649 : Int) * 10891320265103576343025945592526013349369522763712190026921510553346380921204476976754942241 * 57447367512398123450089 := rfl
  have hBridge15 : (q11EdgeS001G030082F04LogP4 * (q11EdgeS001G030082F04LogY ^ 2)) = N3.frac (2917062299199455405348247724369377293415137328268152902977438483384631465194521084610229706060941950608649) (625677677964634508923327752529776580494787087506155982786577710162819995788684387239995780512478320252468841309449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (625677677964634508923327752529776580494787087506155982786577710162819995788684387239995780512478320252468841309449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (625677677964634508923327752529776580494787087506155982786577710162819995788684387239995780512478320252468841309449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2917062299199455405348247724369377293415137328268152902977438483384631465194521084610229706060941950608649 : Int) * 625677677964634508923327752529776580494787087506155982786577710162819995788684387239995780512478320252468841309449 = (2917062299199455405348247724369377293415137328268152902977438483384631465194521084610229706060941950608649 : Int) * 625677677964634508923327752529776580494787087506155982786577710162819995788684387239995780512478320252468841309449 := rfl
  have hBridge19 : (q11EdgeS001G030082F04LogP4 * (q11EdgeS001G030082F04LogY ^ 2)) = q11EdgeS001G030082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F04LogY ^ 2) 4 q11EdgeS001G030082F04LogP4 q11EdgeS001G030082F04LogP5 q11EdgeS001G030082F04LogP4_exact hBridge19
theorem q11EdgeS001G030082F04LogP6_exact : (q11EdgeS001G030082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082F04LogP6 := by
  have hBridge1 : q11EdgeS001G030082F04LogP6 = N3.frac (3613556464232446857000888801988559857340865380137125716954559949962561252202031983712903386076378531202257857502717191042966321) (35943535510338239728671007411627526444546761666089183763495514343364118470505971659409428427263945774063440413407452357842978080355590961) := rfl
  have hBridge2 : q11EdgeS001G030082F04LogP5 = N3.frac (2917062299199455405348247724369377293415137328268152902977438483384631465194521084610229706060941950608649) (625677677964634508923327752529776580494787087506155982786577710162819995788684387239995780512478320252468841309449) := rfl
  have hBridge3 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hInt4 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-35196102227 : Int) * (-35196102227 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 239681804717 * 239681804717 := rfl
  have hBridge8 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F04LogY ^ 2) = (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) := pow_two q11EdgeS001G030082F04LogY
  have hBridge10 : (q11EdgeS001G030082F04LogY ^ 2) = N3.frac (1238765611973434359529) (57447367512398123450089) := hBridge9.trans hBridge8
  have hInt11 : (625677677964634508923327752529776580494787087506155982786577710162819995788684387239995780512478320252468841309449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35943535510338239728671007411627526444546761666089183763495514343364118470505971659409428427263945774063440413407452357842978080355590961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2917062299199455405348247724369377293415137328268152902977438483384631465194521084610229706060941950608649 : Int) * (1238765611973434359529 : Int) * (35943535510338239728671007411627526444546761666089183763495514343364118470505971659409428427263945774063440413407452357842978080355590961 : Int) = (3613556464232446857000888801988559857340865380137125716954559949962561252202031983712903386076378531202257857502717191042966321 : Int) * 625677677964634508923327752529776580494787087506155982786577710162819995788684387239995780512478320252468841309449 * 57447367512398123450089 := rfl
  have hBridge15 : (q11EdgeS001G030082F04LogP5 * (q11EdgeS001G030082F04LogY ^ 2)) = N3.frac (3613556464232446857000888801988559857340865380137125716954559949962561252202031983712903386076378531202257857502717191042966321) (35943535510338239728671007411627526444546761666089183763495514343364118470505971659409428427263945774063440413407452357842978080355590961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35943535510338239728671007411627526444546761666089183763495514343364118470505971659409428427263945774063440413407452357842978080355590961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35943535510338239728671007411627526444546761666089183763495514343364118470505971659409428427263945774063440413407452357842978080355590961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3613556464232446857000888801988559857340865380137125716954559949962561252202031983712903386076378531202257857502717191042966321 : Int) * 35943535510338239728671007411627526444546761666089183763495514343364118470505971659409428427263945774063440413407452357842978080355590961 = (3613556464232446857000888801988559857340865380137125716954559949962561252202031983712903386076378531202257857502717191042966321 : Int) * 35943535510338239728671007411627526444546761666089183763495514343364118470505971659409428427263945774063440413407452357842978080355590961 := rfl
  have hBridge19 : (q11EdgeS001G030082F04LogP5 * (q11EdgeS001G030082F04LogY ^ 2)) = q11EdgeS001G030082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F04LogY ^ 2) 5 q11EdgeS001G030082F04LogP5 q11EdgeS001G030082F04LogP6 q11EdgeS001G030082F04LogP5_exact hBridge19
def q11EdgeS001G030082F04LogPositive : QI := ⟨((2123736460495 : Rat) / 549755813888), ((4247472921059 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082F04LogPositive_exact : logPos q11EdgeS001G030082F04LogArgument q11EdgeS001G030082F04LogK = q11EdgeS001G030082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082F04LogArgument q11EdgeS001G030082F04LogK q11EdgeS001G030082F04LogDown q11EdgeS001G030082F04LogUp q11EdgeS001G030082F04LogY q11EdgeS001G030082F04LogH0 q11EdgeS001G030082F04LogP6 q11EdgeS001G030082F04LogPositive
    q11EdgeS001G030082F04LogDown_exact q11EdgeS001G030082F04LogUp_exact q11EdgeS001G030082F04LogY_exact q11EdgeS001G030082F04LogH0_exact q11EdgeS001G030082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F04LogDown = N3.frac (102242851245) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G030082F04LogUp = N3.frac (817942809961) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082F04LogY = N3.frac (-35196102227) (239681804717) := rfl
  have hBridge7 : q11EdgeS001G030082F04LogH0 = N3.frac (198523722546821949889840196834374639675686225910874915058026367163261878585748951778375844151218545060793197070435812) (197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435) := rfl
  have hBridge8 : q11EdgeS001G030082F04LogP6 = N3.frac (3613556464232446857000888801988559857340865380137125716954559949962561252202031983712903386076378531202257857502717191042966321) (35943535510338239728671007411627526444546761666089183763495514343364118470505971659409428427263945774063440413407452357842978080355590961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (102242851245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102242851244 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (239681804717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 239681804716 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-35196102227 : Int) * 1 < (0 : Int) * 239681804717 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35196102226 rfl
  have hBridge16 : q11EdgeS001G030082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G030082F04LogY) = N3.frac (35196102227) (239681804717) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-35196102227) (239681804717))
  have hInt18 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47238519833097245856012674436902950124544350832405255672502025648036865278963557315753094712159184224981253232355464602234343895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-35196102227 : Int) * (198523722546821949889840196834374639675686225910874915058026367163261878585748951778375844151218545060793197070435812 : Int) * (47238519833097245856012674436902950124544350832405255672502025648036865278963557315753094712159184224981253232355464602234343895 : Int) = (-6987261233242530142290286956476451605641742533534969701392237655539601077476082292149809658773707958577883293797215758593753324 : Int) * 239681804717 * 197088468558859870310848242046879622855857932564439134577771978701288298673435581980598670861430670879527685012476435 := rfl
  have hBridge22 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogH0) = N3.frac (-6987261233242530142290286956476451605641742533534969701392237655539601077476082292149809658773707958577883293797215758593753324) (47238519833097245856012674436902950124544350832405255672502025648036865278963557315753094712159184224981253232355464602234343895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47238519833097245856012674436902950124544350832405255672502025648036865278963557315753094712159184224981253232355464602234343895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47238519833097245856012674436902950124544350832405255672502025648036865278963557315753094712159184224981253232355464602234343895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6987261233242530142290286956476451605641742533534969701392237655539601077476082292149809658773707958577883293797215758593753324 : Int) * (47238519833097245856012674436902950124544350832405255672502025648036865278963557315753094712159184224981253232355464602234343895 : Int) = (-13974522466485060284580573912952903211283485067069939402784475311079202154952164584299619317547415917155766587594431517187506648 : Int) * 1 * 47238519833097245856012674436902950124544350832405255672502025648036865278963557315753094712159184224981253232355464602234343895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogH0)) = N3.frac (-13974522466485060284580573912952903211283485067069939402784475311079202154952164584299619317547415917155766587594431517187506648) (47238519833097245856012674436902950124544350832405255672502025648036865278963557315753094712159184224981253232355464602234343895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (35943535510338239728671007411627526444546761666089183763495514343364118470505971659409428427263945774063440413407452357842978080355590961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8615011459027444909264855464373368428423610259226329303908058982151671128072665023452907059852065489633950928735490744585001875605500286633532363037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (35196102227 : Int) * (3613556464232446857000888801988559857340865380137125716954559949962561252202031983712903386076378531202257857502717191042966321 : Int) * (8615011459027444909264855464373368428423610259226329303908058982151671128072665023452907059852065489633950928735490744585001875605500286633532363037 : Int) = (127183102718161868669348132904648913623477634303951492011883359112682310655251846555882946595318667214142776765879633186218531383234096867 : Int) * 239681804717 * 35943535510338239728671007411627526444546761666089183763495514343364118470505971659409428427263945774063440413407452357842978080355590961 := rfl
  have hBridge32 : ((-q11EdgeS001G030082F04LogY) * q11EdgeS001G030082F04LogP6) = N3.frac (127183102718161868669348132904648913623477634303951492011883359112682310655251846555882946595318667214142776765879633186218531383234096867) (8615011459027444909264855464373368428423610259226329303908058982151671128072665023452907059852065489633950928735490744585001875605500286633532363037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (239681804717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-35196102227 : Int) * (-35196102227 : Int) * (57447367512398123450089 : Int) = (1238765611973434359529 : Int) * 239681804717 * 239681804717 := rfl
  have hBridge37 : (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) = N3.frac (1238765611973434359529) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G030082F04LogY ^ 2) = (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogY) := pow_two q11EdgeS001G030082F04LogY
  have hBridge39 : (q11EdgeS001G030082F04LogY ^ 2) = N3.frac (1238765611973434359529) (57447367512398123450089) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 57447367512398123450089 - (1238765611973434359529 : Int) * 1) * (57447367512398123450089 : Int) = (56208601900424689090560 : Int) * 1 * 57447367512398123450089 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G030082F04LogY ^ 2)) = N3.frac (56208601900424689090560) (57447367512398123450089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (8615011459027444909264855464373368428423610259226329303908058982151671128072665023452907059852065489633950928735490744585001875605500286633532363037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (57447367512398123450089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (8429241764012314985188443590821636012382573043885633062389786995565120137972754313440236740395429498684265799438143796777238695651808178262748692480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (56208601900424689090560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (127183102718161868669348132904648913623477634303951492011883359112682310655251846555882946595318667214142776765879633186218531383234096867 : Int) * 57447367512398123450089 * (8429241764012314985188443590821636012382573043885633062389786995565120137972754313440236740395429498684265799438143796777238695651808178262748692480 : Int) = (127183102718161868669348132904648913623477634303951492011883359112682310655251846555882946595318667214142776765879633186218531383234096867 : Int) * 8615011459027444909264855464373368428423610259226329303908058982151671128072665023452907059852065489633950928735490744585001875605500286633532363037 * (56208601900424689090560 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G030082F04LogY) * q11EdgeS001G030082F04LogP6) / ((1 : Rat) - (q11EdgeS001G030082F04LogY ^ 2))) = N3.frac (127183102718161868669348132904648913623477634303951492011883359112682310655251846555882946595318667214142776765879633186218531383234096867) (8429241764012314985188443590821636012382573043885633062389786995565120137972754313440236740395429498684265799438143796777238695651808178262748692480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8429241764012314985188443590821636012382573043885633062389786995565120137972754313440236740395429498684265799438143796777238695651808178262748692480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (4214620882006157492594221795410818006191286521942816531194893497782560068986377156720118370197714749342132899719071898388619347825904089131374346240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (127183102718161868669348132904648913623477634303951492011883359112682310655251846555882946595318667214142776765879633186218531383234096867 : Int) * (4214620882006157492594221795410818006191286521942816531194893497782560068986377156720118370197714749342132899719071898388619347825904089131374346240 : Int) = (127183102718161868669348132904648913623477634303951492011883359112682310655251846555882946595318667214142776765879633186218531383234096867 : Int) * 1 * 8429241764012314985188443590821636012382573043885633062389786995565120137972754313440236740395429498684265799438143796777238695651808178262748692480 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G030082F04LogY) * q11EdgeS001G030082F04LogP6) / ((1 : Rat) - (q11EdgeS001G030082F04LogY ^ 2)))) = N3.frac (127183102718161868669348132904648913623477634303951492011883359112682310655251846555882946595318667214142776765879633186218531383234096867) (4214620882006157492594221795410818006191286521942816531194893497782560068986377156720118370197714749342132899719071898388619347825904089131374346240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G030082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G030082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G030082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G030082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((817942809961 : Int) * 137438953472 - (102242851245 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS001G030082F04LogUp - q11EdgeS001G030082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (817942809960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (102242851245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (817942809960 : Int) = (1 : Int) * 1099511627776 * (102242851245 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G030082F04LogUp - q11EdgeS001G030082F04LogDown) / q11EdgeS001G030082F04LogDown) = N3.frac (1) (817942809960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (47238519833097245856012674436902950124544350832405255672502025648036865278963557315753094712159184224981253232355464602234343895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4214620882006157492594221795410818006191286521942816531194893497782560068986377156720118370197714749342132899719071898388619347825904089131374346240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (9834115391347700816053184189291908681113001884533238572788084828159306827634880032346942863794667748464976766011167762906778478260442874639873474560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-13974522466485060284580573912952903211283485067069939402784475311079202154952164584299619317547415917155766587594431517187506648 : Int) * 4214620882006157492594221795410818006191286521942816531194893497782560068986377156720118370197714749342132899719071898388619347825904089131374346240 - (127183102718161868669348132904648913623477634303951492011883359112682310655251846555882946595318667214142776765879633186218531383234096867 : Int) * 47238519833097245856012674436902950124544350832405255672502025648036865278963557315753094712159184224981253232355464602234343895) * (9834115391347700816053184189291908681113001884533238572788084828159306827634880032346942863794667748464976766011167762906778478260442874639873474560 : Int) = (-2909216185730833436234199974594331898178994980856413406530396434804440362555063658630748084627364028884096461747636222158721671990769145106557611367 : Int) * 47238519833097245856012674436902950124544350832405255672502025648036865278963557315753094712159184224981253232355464602234343895 * 4214620882006157492594221795410818006191286521942816531194893497782560068986377156720118370197714749342132899719071898388619347825904089131374346240 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082F04LogY) * q11EdgeS001G030082F04LogP6) / ((1 : Rat) - (q11EdgeS001G030082F04LogY ^ 2))))) = N3.frac (-2909216185730833436234199974594331898178994980856413406530396434804440362555063658630748084627364028884096461747636222158721671990769145106557611367) (9834115391347700816053184189291908681113001884533238572788084828159306827634880032346942863794667748464976766011167762906778478260442874639873474560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G030082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (9834115391347700816053184189291908681113001884533238572788084828159306827634880032346942863794667748464976766011167762906778478260442874639873474560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (937854327330370027165716570786658161269474209264110429076012118163996393931854251131719862346140646788118054009548927584340904069942748512256000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2909216185730833436234199974594331898178994980856413406530396434804440362555063658630748084627364028884096461747636222158721671990769145106557611367 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 9834115391347700816053184189291908681113001884533238572788084828159306827634880032346942863794667748464976766011167762906778478260442874639873474560) * (937854327330370027165716570786658161269474209264110429076012118163996393931854251131719862346140646788118054009548927584340904069942748512256000000000000000000000 : Int) = (3622982020869455203862724532969853022214306330892463258409626794643157020594706854127533607236874352245115594675342686674763394339058416515073188346047956061304137 : Int) * 9834115391347700816053184189291908681113001884533238572788084828159306827634880032346942863794667748464976766011167762906778478260442874639873474560 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082F04LogY) * q11EdgeS001G030082F04LogP6) / ((1 : Rat) - (q11EdgeS001G030082F04LogY ^ 2))))) + ((q11EdgeS001G030082F04LogK : Rat) * L2.lo)) = N3.frac (3622982020869455203862724532969853022214306330892463258409626794643157020594706854127533607236874352245115594675342686674763394339058416515073188346047956061304137) (937854327330370027165716570786658161269474209264110429076012118163996393931854251131719862346140646788118054009548927584340904069942748512256000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (47238519833097245856012674436902950124544350832405255672502025648036865278963557315753094712159184224981253232355464602234343895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4214620882006157492594221795410818006191286521942816531194893497782560068986377156720118370197714749342132899719071898388619347825904089131374346240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (29502346174043102448159552567875726043339005653599715718364254484477920482904640097040828591384003245394930298033503288720335434781328623919620423680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-13974522466485060284580573912952903211283485067069939402784475311079202154952164584299619317547415917155766587594431517187506648 : Int) * 4214620882006157492594221795410818006191286521942816531194893497782560068986377156720118370197714749342132899719071898388619347825904089131374346240 + (127183102718161868669348132904648913623477634303951492011883359112682310655251846555882946595318667214142776765879633186218531383234096867 : Int) * 47238519833097245856012674436902950124544350832405255672502025648036865278963557315753094712159184224981253232355464602234343895) * (29502346174043102448159552567875726043339005653599715718364254484477920482904640097040828591384003245394930298033503288720335434781328623919620423680 : Int) = (-8727648555411936870648333762412121833871900151840553339335868416246954060087638626718718402099730834317828044244909791753850151365247995954395477963 : Int) * 47238519833097245856012674436902950124544350832405255672502025648036865278963557315753094712159184224981253232355464602234343895 * 4214620882006157492594221795410818006191286521942816531194893497782560068986377156720118370197714749342132899719071898388619347825904089131374346240 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F04LogY) * q11EdgeS001G030082F04LogP6) / ((1 : Rat) - (q11EdgeS001G030082F04LogY ^ 2))))) = N3.frac (-8727648555411936870648333762412121833871900151840553339335868416246954060087638626718718402099730834317828044244909791753850151365247995954395477963) (29502346174043102448159552567875726043339005653599715718364254484477920482904640097040828591384003245394930298033503288720335434781328623919620423680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (29502346174043102448159552567875726043339005653599715718364254484477920482904640097040828591384003245394930298033503288720335434781328623919620423680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (817942809960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5900469234808620489631910513575145208667801130719943143672850896895584096580928019408165718276800649078986059606700657744067086956265724783924084736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-8727648555411936870648333762412121833871900151840553339335868416246954060087638626718718402099730834317828044244909791753850151365247995954395477963 : Int) * 817942809960 + (1 : Int) * 29502346174043102448159552567875726043339005653599715718364254484477920482904640097040828591384003245394930298033503288720335434781328623919620423680) * (5900469234808620489631910513575145208667801130719943143672850896895584096580928019408165718276800649078986059606700657744067086956265724783924084736 : Int) = (-1745529711075173582208080972950362288137295821077058681601334360578033845381009626037947897470720172644916214011921208525132305490348011437739815311 : Int) * 29502346174043102448159552567875726043339005653599715718364254484477920482904640097040828591384003245394930298033503288720335434781328623919620423680 * 817942809960 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F04LogY) * q11EdgeS001G030082F04LogP6) / ((1 : Rat) - (q11EdgeS001G030082F04LogY ^ 2))))) + ((q11EdgeS001G030082F04LogUp - q11EdgeS001G030082F04LogDown) / q11EdgeS001G030082F04LogDown)) = N3.frac (-1745529711075173582208080972950362288137295821077058681601334360578033845381009626037947897470720172644916214011921208525132305490348011437739815311) (5900469234808620489631910513575145208667801130719943143672850896895584096580928019408165718276800649078986059606700657744067086956265724783924084736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G030082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5900469234808620489631910513575145208667801130719943143672850896895584096580928019408165718276800649078986059606700657744067086956265724783924084736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2813562981991110081497149712359974483808422627792331287228036354491989181795562753395159587038421940364354162028646782753022712209828245536768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1745529711075173582208080972950362288137295821077058681601334360578033845381009626037947897470720172644916214011921208525132305490348011437739815311 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 5900469234808620489631910513575145208667801130719943143672850896895584096580928019408165718276800649078986059606700657744067086956265724783924084736) * (2813562981991110081497149712359974483808422627792331287228036354491989181795562753395159587038421940364354162028646782753022712209828245536768000000000000000000000 : Int) = (10868946062781613177605249055154546828001128903317267205939153319362358153904322471696696537178640545597379987793004096412961397150320429089982726712136785411039269 : Int) * 5900469234808620489631910513575145208667801130719943143672850896895584096580928019408165718276800649078986059606700657744067086956265724783924084736 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F04LogY) * q11EdgeS001G030082F04LogP6) / ((1 : Rat) - (q11EdgeS001G030082F04LogY ^ 2))))) + ((q11EdgeS001G030082F04LogUp - q11EdgeS001G030082F04LogDown) / q11EdgeS001G030082F04LogDown)) + ((q11EdgeS001G030082F04LogK : Rat) * L2.hi)) = N3.frac (10868946062781613177605249055154546828001128903317267205939153319362358153904322471696696537178640545597379987793004096412961397150320429089982726712136785411039269) (2813562981991110081497149712359974483808422627792331287228036354491989181795562753395159587038421940364354162028646782753022712209828245536768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (937854327330370027165716570786658161269474209264110429076012118163996393931854251131719862346140646788118054009548927584340904069942748512256000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247472920990 : Int) * 937854327330370027165716570786658161269474209264110429076012118163996393931854251131719862346140646788118054009548927584340904069942748512256000000000000000000000 ≤ (3622982020869455203862724532969853022214306330892463258409626794643157020594706854127533607236874352245115594675342686674763394339058416515073188346047956061304137 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318325974306360390319433622448935649772709502830259688096053588088801689913483831398045180916995157874910877403800015499997912220153423483981345522237318272909312 rfl
  have hInt115 : (3622982020869455203862724532969853022214306330892463258409626794643157020594706854127533607236874352245115594675342686674763394339058416515073188346047956061304137 : Int) * 1099511627776 < ((4247472920990 : Int)+1) * 937854327330370027165716570786658161269474209264110429076012118163996393931854251131719862346140646788118054009548927584340904069942748512256000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 619528353024009636846282948337722511496764706433850740979958530075194704018370419733674681429145488913207176605748912084342991849789325028274654477762681727090687 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082F04LogY) * q11EdgeS001G030082F04LogP6) / ((1 : Rat) - (q11EdgeS001G030082F04LogY ^ 2))))) + ((q11EdgeS001G030082F04LogK : Rat) * L2.lo))) = N3.frac (4247472920990) 1099511627776 := root129_rdn_cert (4247472920990 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2813562981991110081497149712359974483808422627792331287228036354491989181795562753395159587038421940364354162028646782753022712209828245536768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247472921059 : Int)-1) * 2813562981991110081497149712359974483808422627792331287228036354491989181795562753395159587038421940364354162028646782753022712209828245536768000000000000000000000 < (10868946062781613177605249055154546828001128903317267205939153319362358153904322471696696537178640545597379987793004096412961397150320429089982726712136785411039269 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120408467188251536096478559032153519492525395989098615833122519113605071366700039030534470468371287636766377155914076503162462182462122523929502459795898047135743 rfl
  have hInt119 : (10868946062781613177605249055154546828001128903317267205939153319362358153904322471696696537178640545597379987793004096412961397150320429089982726712136785411039269 : Int) * 1099511627776 ≤ (4247472921059 : Int) * 2813562981991110081497149712359974483808422627792331287228036354491989181795562753395159587038421940364354162028646782753022712209828245536768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2693154514802858545400671153327820964315897231803232671394913835378384110428862714364625116570050652727587784872732706249860250027366123012838497540204101952864256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F04LogY) * q11EdgeS001G030082F04LogP6) / ((1 : Rat) - (q11EdgeS001G030082F04LogY ^ 2))))) + ((q11EdgeS001G030082F04LogUp - q11EdgeS001G030082F04LogDown) / q11EdgeS001G030082F04LogDown)) + ((q11EdgeS001G030082F04LogK : Rat) * L2.hi))) = N3.frac (4247472921059) 1099511627776 := root129_rup_cert (4247472921059 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G030082F04LogPositive.lo = N3.frac (2123736460495) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G030082F04LogPositive.hi = N3.frac (4247472921059) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247472920990 : Int) * 549755813888 = (2123736460495 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082F04LogY) * q11EdgeS001G030082F04LogP6) / ((1 : Rat) - (q11EdgeS001G030082F04LogY ^ 2))))) + ((q11EdgeS001G030082F04LogK : Rat) * L2.lo))) = q11EdgeS001G030082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247472921059 : Int) * 1099511627776 = (4247472921059 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G030082F04LogY * q11EdgeS001G030082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082F04LogY) * q11EdgeS001G030082F04LogP6) / ((1 : Rat) - (q11EdgeS001G030082F04LogY ^ 2))))) + ((q11EdgeS001G030082F04LogUp - q11EdgeS001G030082F04LogDown) / q11EdgeS001G030082F04LogDown)) + ((q11EdgeS001G030082F04LogK : Rat) * L2.hi))) = q11EdgeS001G030082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G030082F04LogValue : QI := ⟨((2123736460495 : Rat) / 549755813888), ((4247472921059 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082F04LogValue_exact : logI q11EdgeS001G030082F04LogArgument = q11EdgeS001G030082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082F04LogArgument q11EdgeS001G030082F04LogK q11EdgeS001G030082F04LogPositive q11EdgeS001G030082F04LogValue q11EdgeS001G030082F04LogK_exact q11EdgeS001G030082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F04LogArgument = N3.frac (1915596160056589055681184513368694298987721) (40234709613440722488007594507218025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt7 : (0 : Int) * 40234709613440722488007594507218025000000 < (1915596160056589055681184513368694298987721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1915596160056589055681184513368694298987720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082F04LogPositive.lo = N3.frac (2123736460495) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G030082F04LogPositive.hi = N3.frac (4247472921059) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G030082F04LogValue.lo = N3.frac (2123736460495) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G030082F04LogValue.hi = N3.frac (4247472921059) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2123736460495 : Int) * 549755813888 = (2123736460495 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G030082F04LogPositive.lo = q11EdgeS001G030082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4247472921059 : Int) * 1099511627776 = (4247472921059 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G030082F04LogPositive.hi = q11EdgeS001G030082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082F04AtanMagnitude : Rat := ((1383828616504727172061 : Rat) / 24789517930000000000)
def q11EdgeS001G030082F04AtanReduced : Rat := ((24789517930000000000 : Rat) / 1383828616504727172061)
def q11EdgeS001G030082F04AtanRatio : Rat := ((24789517930000000000 : Rat) / 1383828616504727172061)
def q11EdgeS001G030082F04AtanDown : Rat := ((19696343091 : Rat) / 1099511627776)
def q11EdgeS001G030082F04AtanUp : Rat := ((4924085773 : Rat) / 274877906944)
def q11EdgeS001G030082F04AtanIndex : Nat := 0
theorem q11EdgeS001G030082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082F04AtanArgument = q11EdgeS001G030082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082F04AtanArgument = N3.frac (1383828616504727172061) (24789517930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (0 : Int) * 24789517930000000000 ≤ (1383828616504727172061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1383828616504727172061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082F04AtanMagnitude = N3.frac (1383828616504727172061) (24789517930000000000) := rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1383828616504727172061 : Int) * 24789517930000000000 = (1383828616504727172061 : Int) * 24789517930000000000 := rfl
  have hBridge11 : q11EdgeS001G030082F04AtanArgument = q11EdgeS001G030082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082F04AtanMagnitude = q11EdgeS001G030082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G030082F04AtanMagnitude = N3.frac (1383828616504727172061) (24789517930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (1 : Int) * 24789517930000000000 < (1383828616504727172061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1359039098574727172060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1383828616504727172061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1383828616504727172061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24789517930000000000 * (1383828616504727172061 : Int) = (24789517930000000000 : Int) * 1 * (1383828616504727172061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082F04AtanMagnitude) = N3.frac (24789517930000000000) (1383828616504727172061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082F04AtanReduced = N3.frac (24789517930000000000) (1383828616504727172061) := rfl
  have hInt14 : (1383828616504727172061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1383828616504727172061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24789517930000000000 : Int) * 1383828616504727172061 = (24789517930000000000 : Int) * 1383828616504727172061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082F04AtanMagnitude) = q11EdgeS001G030082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082F04AtanIndex_exact : atIdx q11EdgeS001G030082F04AtanReduced = q11EdgeS001G030082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G030082F04AtanReduced = N3.frac (24789517930000000000) (1383828616504727172061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1383828616504727172061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1383828616504727172060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24789517930000000000 : Int) * 8 < (1 : Int) * 1383828616504727172061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1185512473064727172060 rfl
  have hBridge13 : q11EdgeS001G030082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082F04AtanIndex]
theorem q11EdgeS001G030082F04AtanRatio_exact : (q11EdgeS001G030082F04AtanReduced - (q11EdgeS001G030082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082F04AtanReduced * ((q11EdgeS001G030082F04AtanIndex : Rat) / 4)) = q11EdgeS001G030082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G030082F04AtanReduced = N3.frac (24789517930000000000) (1383828616504727172061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1383828616504727172061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1383828616504727172061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24789517930000000000 : Int) * 1 - (0 : Int) * 1383828616504727172061) * (1383828616504727172061 : Int) = (24789517930000000000 : Int) * 1383828616504727172061 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082F04AtanReduced - ((q11EdgeS001G030082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (24789517930000000000) (1383828616504727172061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1383828616504727172061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24789517930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1383828616504727172061 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082F04AtanReduced * ((q11EdgeS001G030082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082F04AtanReduced * ((q11EdgeS001G030082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1383828616504727172061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1383828616504727172061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24789517930000000000 : Int) * 1 * (1383828616504727172061 : Int) = (24789517930000000000 : Int) * 1383828616504727172061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082F04AtanReduced - ((q11EdgeS001G030082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082F04AtanReduced * ((q11EdgeS001G030082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24789517930000000000) (1383828616504727172061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082F04AtanRatio = N3.frac (24789517930000000000) (1383828616504727172061) := rfl
  have hInt35 : (1383828616504727172061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1383828616504727172061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24789517930000000000 : Int) * 1383828616504727172061 = (24789517930000000000 : Int) * 1383828616504727172061 := rfl
  have hBridge38 : ((q11EdgeS001G030082F04AtanReduced - ((q11EdgeS001G030082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082F04AtanReduced * ((q11EdgeS001G030082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082F04AtanDown_exact : rdn q11EdgeS001G030082F04AtanRatio = q11EdgeS001G030082F04AtanDown := by
  have hBridge1 : q11EdgeS001G030082F04AtanRatio = N3.frac (24789517930000000000) (1383828616504727172061) := rfl
  have hInt2 : 0 < (1383828616504727172061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (19696343091 : Int) * 1383828616504727172061 ≤ (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1175666419416354419449 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 < ((19696343091 : Int)+1) * 1383828616504727172061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208162197088372752611 rfl
  have hBridge5 : (rdn q11EdgeS001G030082F04AtanRatio) = N3.frac (19696343091) 1099511627776 := root129_rdn_cert (19696343091 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19696343091 : Int) * 1099511627776 = (19696343091 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082F04AtanRatio) = q11EdgeS001G030082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082F04AtanUp_exact : rup q11EdgeS001G030082F04AtanRatio = q11EdgeS001G030082F04AtanUp := by
  have hBridge1 : q11EdgeS001G030082F04AtanRatio = N3.frac (24789517930000000000) (1383828616504727172061) := rfl
  have hInt2 : 0 < (1383828616504727172061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((19696343092 : Int)-1) * 1383828616504727172061 < (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1175666419416354419448 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 ≤ (19696343092 : Int) * 1383828616504727172061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 208162197088372752612 rfl
  have hBridge5 : (rup q11EdgeS001G030082F04AtanRatio) = N3.frac (19696343092) 1099511627776 := root129_rup_cert (19696343092 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082F04AtanUp = N3.frac (4924085773) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19696343092 : Int) * 274877906944 = (4924085773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082F04AtanRatio) = q11EdgeS001G030082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082F04AtanH0 : Rat := ((994059880440938822370011654778879672711800916068561950333388754248800231120188891200842085544978212095794426980007671666437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G030082F04AtanH1 : Rat := ((822196708212752473102779656554517112631132094707299647199007730910294151810203387890454296718394249 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G030082F04AtanH2 : Rat := ((136016047670382321964698594245883389265396136174582020296683548922638100277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G030082F04AtanH3 : Rat := ((16072506526969254026838817043810855885962566203895 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G030082F04AtanH4 : Rat := ((13294692502380495470859407 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G030082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082F04AtanP1 : Rat := ((387945931158383434281 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G030082F04AtanP2 : Rat := ((150502045502345178759325033476643845986961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G030082F04AtanP3 : Rat := ((58386656183648693890124534295107517142398344535009923126410041 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G030082F04AtanP4 : Rat := ((22650865700389978650688639338594939895341077444645315841897513706667797784182015521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G030082F04AtanP5 : Rat := ((8787311185681279229777001199026775353664799821598926576607692558518162767601544946600784727612425475401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G030082F04AtanP6 : Rat := ((3409001620307602263750848729645954626196660504105348834409948223162389421547832170794667086528196850471389619653184465621681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G030082F04AtanH6_exact : hsum (-q11EdgeS001G030082F04AtanDown ^ 2) 6 0 = q11EdgeS001G030082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19696343091 : Int) * (19696343091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (387945931158383434281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04AtanDown ^ 2) = (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) := pow_two q11EdgeS001G030082F04AtanDown
  have hBridge8 : (q11EdgeS001G030082F04AtanDown ^ 2) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F04AtanDown ^ 2)) = N3.frac (-387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082F04AtanH5_exact : hsum (-q11EdgeS001G030082F04AtanDown ^ 2) 5 1 = q11EdgeS001G030082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19696343091 : Int) * (19696343091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (387945931158383434281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04AtanDown ^ 2) = (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) := pow_two q11EdgeS001G030082F04AtanDown
  have hBridge8 : (q11EdgeS001G030082F04AtanDown ^ 2) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F04AtanDown ^ 2)) = N3.frac (-387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-387945931158383434281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH6)) = q11EdgeS001G030082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F04AtanDown ^ 2) 5 0 q11EdgeS001G030082F04AtanH6 q11EdgeS001G030082F04AtanH5 q11EdgeS001G030082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c97dfac6c85edc82 : q11EdgeS001G030082F04AtanH4 = N3.frac (13294692502380495470859407) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F04AtanH4_exact : hsum (-q11EdgeS001G030082F04AtanDown ^ 2) 4 2 = q11EdgeS001G030082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19696343091 : Int) * (19696343091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (387945931158383434281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04AtanDown ^ 2) = (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) := pow_two q11EdgeS001G030082F04AtanDown
  have hBridge8 : (q11EdgeS001G030082F04AtanDown ^ 2) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F04AtanDown ^ 2)) = N3.frac (-387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F04AtanH4 = N3.frac (13294692502380495470859407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c97dfac6c85edc82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-387945931158383434281 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-387945931158383434281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH5) = N3.frac (-387945931158383434281) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-387945931158383434281 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13294692502380495470859407 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH5)) = N3.frac (13294692502380495470859407) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13294692502380495470859407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13294692502380495470859407 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH5)) = q11EdgeS001G030082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F04AtanDown ^ 2) 4 1 q11EdgeS001G030082F04AtanH5 q11EdgeS001G030082F04AtanH4 q11EdgeS001G030082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ca5ae37c5eeea4a7 : q11EdgeS001G030082F04AtanH3 = N3.frac (16072506526969254026838817043810855885962566203895) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F04AtanH3_exact : hsum (-q11EdgeS001G030082F04AtanDown ^ 2) 3 3 = q11EdgeS001G030082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19696343091 : Int) * (19696343091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (387945931158383434281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04AtanDown ^ 2) = (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) := pow_two q11EdgeS001G030082F04AtanDown
  have hBridge8 : (q11EdgeS001G030082F04AtanDown ^ 2) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F04AtanDown ^ 2)) = N3.frac (-387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F04AtanH3 = N3.frac (16072506526969254026838817043810855885962566203895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ca5ae37c5eeea4a7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F04AtanH4 = N3.frac (13294692502380495470859407) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c97dfac6c85edc82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-387945931158383434281 : Int) * (13294692502380495470859407 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-573069095811153343102302295465332893241681263 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH4) = N3.frac (-573069095811153343102302295465332893241681263) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-573069095811153343102302295465332893241681263 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16072506526969254026838817043810855885962566203895 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH4)) = N3.frac (16072506526969254026838817043810855885962566203895) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16072506526969254026838817043810855885962566203895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16072506526969254026838817043810855885962566203895 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH4)) = q11EdgeS001G030082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F04AtanDown ^ 2) 3 2 q11EdgeS001G030082F04AtanH4 q11EdgeS001G030082F04AtanH3 q11EdgeS001G030082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_56194c541c7b5f5b : q11EdgeS001G030082F04AtanH2 = N3.frac (136016047670382321964698594245883389265396136174582020296683548922638100277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F04AtanH2_exact : hsum (-q11EdgeS001G030082F04AtanDown ^ 2) 2 4 = q11EdgeS001G030082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19696343091 : Int) * (19696343091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (387945931158383434281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04AtanDown ^ 2) = (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) := pow_two q11EdgeS001G030082F04AtanDown
  have hBridge8 : (q11EdgeS001G030082F04AtanDown ^ 2) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F04AtanDown ^ 2)) = N3.frac (-387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F04AtanH2 = N3.frac (136016047670382321964698594245883389265396136174582020296683548922638100277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_56194c541c7b5f5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F04AtanH3 = N3.frac (16072506526969254026838817043810855885962566203895) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ca5ae37c5eeea4a7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-387945931158383434281 : Int) * (16072506526969254026838817043810855885962566203895 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-6235263510654282643062662264267290664024776968127895736025715378724495 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH3) = N3.frac (-6235263510654282643062662264267290664024776968127895736025715378724495) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-6235263510654282643062662264267290664024776968127895736025715378724495 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (136016047670382321964698594245883389265396136174582020296683548922638100277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH3)) = N3.frac (136016047670382321964698594245883389265396136174582020296683548922638100277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (136016047670382321964698594245883389265396136174582020296683548922638100277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (136016047670382321964698594245883389265396136174582020296683548922638100277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH3)) = q11EdgeS001G030082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F04AtanDown ^ 2) 2 3 q11EdgeS001G030082F04AtanH3 q11EdgeS001G030082F04AtanH2 q11EdgeS001G030082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c88f3530bf1de63a : q11EdgeS001G030082F04AtanH1 = N3.frac (822196708212752473102779656554517112631132094707299647199007730910294151810203387890454296718394249) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F04AtanH1_exact : hsum (-q11EdgeS001G030082F04AtanDown ^ 2) 1 5 = q11EdgeS001G030082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19696343091 : Int) * (19696343091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (387945931158383434281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04AtanDown ^ 2) = (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) := pow_two q11EdgeS001G030082F04AtanDown
  have hBridge8 : (q11EdgeS001G030082F04AtanDown ^ 2) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F04AtanDown ^ 2)) = N3.frac (-387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F04AtanH1 = N3.frac (822196708212752473102779656554517112631132094707299647199007730910294151810203387890454296718394249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c88f3530bf1de63a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F04AtanH2 = N3.frac (136016047670382321964698594245883389265396136174582020296683548922638100277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_56194c541c7b5f5b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-387945931158383434281 : Int) * (136016047670382321964698594245883389265396136174582020296683548922638100277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-52766872265969539767900106920150496969715466670556410201096033753480871781074622795368917395837 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH2) = N3.frac (-52766872265969539767900106920150496969715466670556410201096033753480871781074622795368917395837) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-52766872265969539767900106920150496969715466670556410201096033753480871781074622795368917395837 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822196708212752473102779656554517112631132094707299647199007730910294151810203387890454296718394249 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH2)) = N3.frac (822196708212752473102779656554517112631132094707299647199007730910294151810203387890454296718394249) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822196708212752473102779656554517112631132094707299647199007730910294151810203387890454296718394249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822196708212752473102779656554517112631132094707299647199007730910294151810203387890454296718394249 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH2)) = q11EdgeS001G030082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F04AtanDown ^ 2) 1 4 q11EdgeS001G030082F04AtanH2 q11EdgeS001G030082F04AtanH1 q11EdgeS001G030082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_096f0dd3d5460e3f : q11EdgeS001G030082F04AtanH0 = N3.frac (994059880440938822370011654778879672711800916068561950333388754248800231120188891200842085544978212095794426980007671666437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F04AtanH0_exact : hsum (-q11EdgeS001G030082F04AtanDown ^ 2) 0 6 = q11EdgeS001G030082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (19696343091 : Int) * (19696343091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (387945931158383434281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082F04AtanDown ^ 2) = (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) := pow_two q11EdgeS001G030082F04AtanDown
  have hBridge8 : (q11EdgeS001G030082F04AtanDown ^ 2) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082F04AtanDown ^ 2)) = N3.frac (-387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082F04AtanH0 = N3.frac (994059880440938822370011654778879672711800916068561950333388754248800231120188891200842085544978212095794426980007671666437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_096f0dd3d5460e3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082F04AtanH1 = N3.frac (822196708212752473102779656554517112631132094707299647199007730910294151810203387890454296718394249) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c88f3530bf1de63a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-387945931158383434281 : Int) * (822196708212752473102779656554517112631132094707299647199007730910294151810203387890454296718394249 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-106322622520984647517226442279898905135814170689102106415098019349103356294968731571375467874853007028294229500113283323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH1) = N3.frac (-106322622520984647517226442279898905135814170689102106415098019349103356294968731571375467874853007028294229500113283323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-106322622520984647517226442279898905135814170689102106415098019349103356294968731571375467874853007028294229500113283323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (994059880440938822370011654778879672711800916068561950333388754248800231120188891200842085544978212095794426980007671666437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH1)) = N3.frac (994059880440938822370011654778879672711800916068561950333388754248800231120188891200842085544978212095794426980007671666437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (994059880440938822370011654778879672711800916068561950333388754248800231120188891200842085544978212095794426980007671666437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (994059880440938822370011654778879672711800916068561950333388754248800231120188891200842085544978212095794426980007671666437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082F04AtanDown ^ 2)) * q11EdgeS001G030082F04AtanH1)) = q11EdgeS001G030082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082F04AtanDown ^ 2) 0 5 q11EdgeS001G030082F04AtanH1 q11EdgeS001G030082F04AtanH0 q11EdgeS001G030082F04AtanH1_exact hBridge33
theorem q11EdgeS001G030082F04AtanP0_exact : (q11EdgeS001G030082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G030082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e8b13da4a189e103 : q11EdgeS001G030082F04AtanP1 = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F04AtanP1_exact : (q11EdgeS001G030082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G030082F04AtanP1 = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8b13da4a189e103
  have hBridge2 : q11EdgeS001G030082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19696343091 : Int) * (19696343091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (387945931158383434281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F04AtanDown ^ 2) = (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) := pow_two q11EdgeS001G030082F04AtanDown
  have hBridge10 : (q11EdgeS001G030082F04AtanDown ^ 2) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (387945931158383434281 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (387945931158383434281 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F04AtanP0 * (q11EdgeS001G030082F04AtanDown ^ 2)) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (387945931158383434281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (387945931158383434281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F04AtanP0 * (q11EdgeS001G030082F04AtanDown ^ 2)) = q11EdgeS001G030082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F04AtanDown ^ 2) 0 q11EdgeS001G030082F04AtanP0 q11EdgeS001G030082F04AtanP1 q11EdgeS001G030082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e26c7c3c4ad7aa02 : q11EdgeS001G030082F04AtanP2 = N3.frac (150502045502345178759325033476643845986961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F04AtanP2_exact : (q11EdgeS001G030082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G030082F04AtanP2 = N3.frac (150502045502345178759325033476643845986961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e26c7c3c4ad7aa02
  have hBridge2 : q11EdgeS001G030082F04AtanP1 = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e8b13da4a189e103
  have hBridge3 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19696343091 : Int) * (19696343091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (387945931158383434281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F04AtanDown ^ 2) = (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) := pow_two q11EdgeS001G030082F04AtanDown
  have hBridge10 : (q11EdgeS001G030082F04AtanDown ^ 2) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (387945931158383434281 : Int) * (387945931158383434281 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (150502045502345178759325033476643845986961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F04AtanP1 * (q11EdgeS001G030082F04AtanDown ^ 2)) = N3.frac (150502045502345178759325033476643845986961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150502045502345178759325033476643845986961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (150502045502345178759325033476643845986961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F04AtanP1 * (q11EdgeS001G030082F04AtanDown ^ 2)) = q11EdgeS001G030082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F04AtanDown ^ 2) 1 q11EdgeS001G030082F04AtanP1 q11EdgeS001G030082F04AtanP2 q11EdgeS001G030082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_02988b9a73c14efe : q11EdgeS001G030082F04AtanP3 = N3.frac (58386656183648693890124534295107517142398344535009923126410041) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F04AtanP3_exact : (q11EdgeS001G030082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G030082F04AtanP3 = N3.frac (58386656183648693890124534295107517142398344535009923126410041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02988b9a73c14efe
  have hBridge2 : q11EdgeS001G030082F04AtanP2 = N3.frac (150502045502345178759325033476643845986961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e26c7c3c4ad7aa02
  have hBridge3 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19696343091 : Int) * (19696343091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (387945931158383434281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F04AtanDown ^ 2) = (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) := pow_two q11EdgeS001G030082F04AtanDown
  have hBridge10 : (q11EdgeS001G030082F04AtanDown ^ 2) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150502045502345178759325033476643845986961 : Int) * (387945931158383434281 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (58386656183648693890124534295107517142398344535009923126410041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F04AtanP2 * (q11EdgeS001G030082F04AtanDown ^ 2)) = N3.frac (58386656183648693890124534295107517142398344535009923126410041) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58386656183648693890124534295107517142398344535009923126410041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (58386656183648693890124534295107517142398344535009923126410041 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F04AtanP2 * (q11EdgeS001G030082F04AtanDown ^ 2)) = q11EdgeS001G030082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F04AtanDown ^ 2) 2 q11EdgeS001G030082F04AtanP2 q11EdgeS001G030082F04AtanP3 q11EdgeS001G030082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4ad8e0954ffe9a54 : q11EdgeS001G030082F04AtanP4 = N3.frac (22650865700389978650688639338594939895341077444645315841897513706667797784182015521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F04AtanP4_exact : (q11EdgeS001G030082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G030082F04AtanP4 = N3.frac (22650865700389978650688639338594939895341077444645315841897513706667797784182015521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ad8e0954ffe9a54
  have hBridge2 : q11EdgeS001G030082F04AtanP3 = N3.frac (58386656183648693890124534295107517142398344535009923126410041) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_02988b9a73c14efe
  have hBridge3 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19696343091 : Int) * (19696343091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (387945931158383434281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F04AtanDown ^ 2) = (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) := pow_two q11EdgeS001G030082F04AtanDown
  have hBridge10 : (q11EdgeS001G030082F04AtanDown ^ 2) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58386656183648693890124534295107517142398344535009923126410041 : Int) * (387945931158383434281 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (22650865700389978650688639338594939895341077444645315841897513706667797784182015521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F04AtanP3 * (q11EdgeS001G030082F04AtanDown ^ 2)) = N3.frac (22650865700389978650688639338594939895341077444645315841897513706667797784182015521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22650865700389978650688639338594939895341077444645315841897513706667797784182015521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (22650865700389978650688639338594939895341077444645315841897513706667797784182015521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F04AtanP3 * (q11EdgeS001G030082F04AtanDown ^ 2)) = q11EdgeS001G030082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F04AtanDown ^ 2) 3 q11EdgeS001G030082F04AtanP3 q11EdgeS001G030082F04AtanP4 q11EdgeS001G030082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_08ad56c0f163a52b : q11EdgeS001G030082F04AtanP5 = N3.frac (8787311185681279229777001199026775353664799821598926576607692558518162767601544946600784727612425475401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F04AtanP5_exact : (q11EdgeS001G030082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G030082F04AtanP5 = N3.frac (8787311185681279229777001199026775353664799821598926576607692558518162767601544946600784727612425475401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08ad56c0f163a52b
  have hBridge2 : q11EdgeS001G030082F04AtanP4 = N3.frac (22650865700389978650688639338594939895341077444645315841897513706667797784182015521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4ad8e0954ffe9a54
  have hBridge3 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19696343091 : Int) * (19696343091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (387945931158383434281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F04AtanDown ^ 2) = (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) := pow_two q11EdgeS001G030082F04AtanDown
  have hBridge10 : (q11EdgeS001G030082F04AtanDown ^ 2) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22650865700389978650688639338594939895341077444645315841897513706667797784182015521 : Int) * (387945931158383434281 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8787311185681279229777001199026775353664799821598926576607692558518162767601544946600784727612425475401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F04AtanP4 * (q11EdgeS001G030082F04AtanDown ^ 2)) = N3.frac (8787311185681279229777001199026775353664799821598926576607692558518162767601544946600784727612425475401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8787311185681279229777001199026775353664799821598926576607692558518162767601544946600784727612425475401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8787311185681279229777001199026775353664799821598926576607692558518162767601544946600784727612425475401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F04AtanP4 * (q11EdgeS001G030082F04AtanDown ^ 2)) = q11EdgeS001G030082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F04AtanDown ^ 2) 4 q11EdgeS001G030082F04AtanP4 q11EdgeS001G030082F04AtanP5 q11EdgeS001G030082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d7fab40001e3970e : q11EdgeS001G030082F04AtanP6 = N3.frac (3409001620307602263750848729645954626196660504105348834409948223162389421547832170794667086528196850471389619653184465621681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F04AtanP6_exact : (q11EdgeS001G030082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G030082F04AtanP6 = N3.frac (3409001620307602263750848729645954626196660504105348834409948223162389421547832170794667086528196850471389619653184465621681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d7fab40001e3970e
  have hBridge2 : q11EdgeS001G030082F04AtanP5 = N3.frac (8787311185681279229777001199026775353664799821598926576607692558518162767601544946600784727612425475401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_08ad56c0f163a52b
  have hBridge3 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (19696343091 : Int) * (19696343091 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (387945931158383434281 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082F04AtanDown ^ 2) = (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanDown) := pow_two q11EdgeS001G030082F04AtanDown
  have hBridge10 : (q11EdgeS001G030082F04AtanDown ^ 2) = N3.frac (387945931158383434281) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8787311185681279229777001199026775353664799821598926576607692558518162767601544946600784727612425475401 : Int) * (387945931158383434281 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3409001620307602263750848729645954626196660504105348834409948223162389421547832170794667086528196850471389619653184465621681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082F04AtanP5 * (q11EdgeS001G030082F04AtanDown ^ 2)) = N3.frac (3409001620307602263750848729645954626196660504105348834409948223162389421547832170794667086528196850471389619653184465621681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3409001620307602263750848729645954626196660504105348834409948223162389421547832170794667086528196850471389619653184465621681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3409001620307602263750848729645954626196660504105348834409948223162389421547832170794667086528196850471389619653184465621681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082F04AtanP5 * (q11EdgeS001G030082F04AtanDown ^ 2)) = q11EdgeS001G030082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082F04AtanDown ^ 2) 5 q11EdgeS001G030082F04AtanP5 q11EdgeS001G030082F04AtanP6 q11EdgeS001G030082F04AtanP5_exact hBridge19
def q11EdgeS001G030082F04AtanSeries : QI := ⟨((307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061 : Rat) / (5005 * 2 ^ 520)), ((307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G030082F04AtanShifted : QI := ⟨((307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061 : Rat) / (5005 * 2 ^ 520)), ((307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G030082F04AtanPositive : QI := ⟨((508828081008124627340182213291177184536731140259040886922918832968237677699015925760424918059594448456243297538436674195571871216059782877760106479457181541537156490602593673 : Rat) / (95462799072265625 * 2 ^ 520)), ((508828081008422638196434483482119813213109876429817278113802200251601462806642922879501593269543121758868149038102495464918292691135492310267942549669817286285364203329045111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G030082F04AtanValue : QI := ⟨((853707294771 : Rat) / 549755813888), ((213426823693 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_07572af15ff651f4 : q11EdgeS001G030082F04AtanSeries.lo = N3.frac (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d3e10d59456efaa5 : q11EdgeS001G030082F04AtanSeries.hi = N3.frac (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F04AtanSeries_exact : atser q11EdgeS001G030082F04AtanRatio = q11EdgeS001G030082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082F04AtanRatio q11EdgeS001G030082F04AtanDown q11EdgeS001G030082F04AtanUp q11EdgeS001G030082F04AtanH0 q11EdgeS001G030082F04AtanP6 q11EdgeS001G030082F04AtanSeries
    q11EdgeS001G030082F04AtanDown_exact q11EdgeS001G030082F04AtanUp_exact q11EdgeS001G030082F04AtanH0_exact q11EdgeS001G030082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F04AtanDown = N3.frac (19696343091) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G030082F04AtanUp = N3.frac (4924085773) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G030082F04AtanH0 = N3.frac (994059880440938822370011654778879672711800916068561950333388754248800231120188891200842085544978212095794426980007671666437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_096f0dd3d5460e3f
  have hBridge7 : q11EdgeS001G030082F04AtanP6 = N3.frac (3409001620307602263750848729645954626196660504105348834409948223162389421547832170794667086528196850471389619653184465621681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d7fab40001e3970e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (19696343091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19696343091 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (19696343091 : Int) * (994059880440938822370011654778879672711800916068561950333388754248800231120188891200842085544978212095794426980007671666437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (19579344458163171407541255302193463774337421207374491052754526736365453327263335657818656705005862577558533192003978098954222861536767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanH0) = N3.frac (19579344458163171407541255302193463774337421207374491052754526736365453327263335657818656705005862577558533192003978098954222861536767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (19696343091 : Int) * (3409001620307602263750848729645954626196660504105348834409948223162389421547832170794667086528196850471389619653184465621681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (67144865511353447142404989121548225277788081727307964650775286746952255054155130703259073049384749212470115028225117665596123584155971 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanP6) = N3.frac (67144865511353447142404989121548225277788081727307964650775286746952255054155130703259073049384749212470115028225117665596123584155971) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (67144865511353447142404989121548225277788081727307964650775286746952255054155130703259073049384749212470115028225117665596123584155971 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (67144865511353447142404989121548225277788081727307964650775286746952255054155130703259073049384749212470115028225117665596123584155971 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanP6) / (13 : Rat)) = N3.frac (67144865511353447142404989121548225277788081727307964650775286746952255054155130703259073049384749212470115028225117665596123584155971) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((19579344458163171407541255302193463774337421207374491052754526736365453327263335657818656705005862577558533192003978098954222861536767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (67144865511353447142404989121548225277788081727307964650775286746952255054155130703259073049384749212470115028225117665596123584155971 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanH0) - ((q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanP6) / (13 : Rat))) = N3.frac (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((19579344458163171407541255302193463774337421207374491052754526736365453327263335657818656705005862577558533192003978098954222861536767 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (67144865511353447142404989121548225277788081727307964650775286746952255054155130703259073049384749212470115028225117665596123584155971 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (307709675605826774216429403495451458084667754339285216618011843879328368500217423812065118236606981478693779698406146949717182495302073533104141326597497697731 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanH0) + ((q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanP6) / (13 : Rat))) = N3.frac (307709675605826774216429403495451458084667754339285216618011843879328368500217423812065118236606981478693779698406146949717182495302073533104141326597497697731) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4924085773 : Int) * 1099511627776 - (19696343091 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G030082F04AtanUp - q11EdgeS001G030082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((307709675605826774216429403495451458084667754339285216618011843879328368500217423812065118236606981478693779698406146949717182495302073533104141326597497697731 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanH0) + ((q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G030082F04AtanUp - q11EdgeS001G030082F04AtanDown)) = N3.frac (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082F04AtanSeries.lo = N3.frac (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07572af15ff651f4
  have hBridge52 : q11EdgeS001G030082F04AtanSeries.hi = N3.frac (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3e10d59456efaa5
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanH0) - ((q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanP6) / (13 : Rat))) = q11EdgeS001G030082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanH0) + ((q11EdgeS001G030082F04AtanDown * q11EdgeS001G030082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G030082F04AtanUp - q11EdgeS001G030082F04AtanDown)) = q11EdgeS001G030082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_0547f779fff19917 : q11EdgeS001G030082F04AtanShifted.lo = N3.frac (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ceec96ab3e829f71 : q11EdgeS001G030082F04AtanShifted.hi = N3.frac (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F04AtanShifted_exact : atanS q11EdgeS001G030082F04AtanReduced = q11EdgeS001G030082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082F04AtanReduced q11EdgeS001G030082F04AtanRatio q11EdgeS001G030082F04AtanIndex q11EdgeS001G030082F04AtanSeries q11EdgeS001G030082F04AtanShifted
    q11EdgeS001G030082F04AtanIndex_exact q11EdgeS001G030082F04AtanRatio_exact q11EdgeS001G030082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F04AtanSeries.lo = N3.frac (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_07572af15ff651f4
  have hBridge5 : q11EdgeS001G030082F04AtanSeries.hi = N3.frac (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d3e10d59456efaa5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082F04AtanSeries.lo) = N3.frac (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082F04AtanSeries.hi) = N3.frac (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082F04AtanShifted.lo = N3.frac (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0547f779fff19917
  have hBridge17 : q11EdgeS001G030082F04AtanShifted.hi = N3.frac (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ceec96ab3e829f71
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082F04AtanSeries.lo) = q11EdgeS001G030082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082F04AtanSeries.hi) = q11EdgeS001G030082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_aece5f132e8de0fe : q11EdgeS001G030082F04AtanPositive.lo = N3.frac (508828081008124627340182213291177184536731140259040886922918832968237677699015925760424918059594448456243297538436674195571871216059782877760106479457181541537156490602593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e2a4819956f532e2 : q11EdgeS001G030082F04AtanPositive.hi = N3.frac (508828081008422638196434483482119813213109876429817278113802200251601462806642922879501593269543121758868149038102495464918292691135492310267942549669817286285364203329045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082F04AtanPositive_exact : atanP q11EdgeS001G030082F04AtanMagnitude = q11EdgeS001G030082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082F04AtanMagnitude q11EdgeS001G030082F04AtanReduced q11EdgeS001G030082F04AtanShifted q11EdgeS001G030082F04AtanPositive
    q11EdgeS001G030082F04AtanReduced_exact q11EdgeS001G030082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F04AtanMagnitude = N3.frac (1383828616504727172061) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (1 : Int) * 24789517930000000000 < (1383828616504727172061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1359039098574727172060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082F04AtanShifted.lo = N3.frac (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0547f779fff19917
  have hBridge24 : q11EdgeS001G030082F04AtanShifted.hi = N3.frac (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ceec96ab3e829f71
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (307709675621451125710760944613516352219782551699556950322050024489378449083142409364858045165309113524526557014061080739979822642893790651378979194555480028611 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508828081008124627340182213291177184536731140259040886922918832968237677699015925760424918059594448456243297538436674195571871216059782877760106479457181541537156490602593673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082F04AtanShifted.hi) = N3.frac (508828081008124627340182213291177184536731140259040886922918832968237677699015925760424918059594448456243297538436674195571871216059782877760106479457181541537156490602593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (307709675605826774216377701949007715930368102497661624484547947056398341367436326841269965000215282028052270212158120692823580506730340192501632311437697600061 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (508828081008422638196434483482119813213109876429817278113802200251601462806642922879501593269543121758868149038102495464918292691135492310267942549669817286285364203329045111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082F04AtanShifted.lo) = N3.frac (508828081008422638196434483482119813213109876429817278113802200251601462806642922879501593269543121758868149038102495464918292691135492310267942549669817286285364203329045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082F04AtanPositive.lo = N3.frac (508828081008124627340182213291177184536731140259040886922918832968237677699015925760424918059594448456243297538436674195571871216059782877760106479457181541537156490602593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aece5f132e8de0fe
  have hBridge46 : q11EdgeS001G030082F04AtanPositive.hi = N3.frac (508828081008422638196434483482119813213109876429817278113802200251601462806642922879501593269543121758868149038102495464918292691135492310267942549669817286285364203329045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2a4819956f532e2
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (508828081008124627340182213291177184536731140259040886922918832968237677699015925760424918059594448456243297538436674195571871216059782877760106479457181541537156490602593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508828081008124627340182213291177184536731140259040886922918832968237677699015925760424918059594448456243297538436674195571871216059782877760106479457181541537156490602593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082F04AtanShifted.hi) = q11EdgeS001G030082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (508828081008422638196434483482119813213109876429817278113802200251601462806642922879501593269543121758868149038102495464918292691135492310267942549669817286285364203329045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (508828081008422638196434483482119813213109876429817278113802200251601462806642922879501593269543121758868149038102495464918292691135492310267942549669817286285364203329045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082F04AtanShifted.lo) = q11EdgeS001G030082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082F04AtanValue_exact : atanI q11EdgeS001G030082F04AtanArgument = q11EdgeS001G030082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082F04AtanArgument q11EdgeS001G030082F04AtanMagnitude q11EdgeS001G030082F04AtanPositive q11EdgeS001G030082F04AtanValue
    q11EdgeS001G030082F04AtanMagnitude_exact q11EdgeS001G030082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F04AtanArgument = N3.frac (1383828616504727172061) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (0 : Int) * 24789517930000000000 ≤ (1383828616504727172061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1383828616504727172061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082F04AtanPositive.lo = N3.frac (508828081008124627340182213291177184536731140259040886922918832968237677699015925760424918059594448456243297538436674195571871216059782877760106479457181541537156490602593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aece5f132e8de0fe
  have hBridge10 : q11EdgeS001G030082F04AtanPositive.hi = N3.frac (508828081008422638196434483482119813213109876429817278113802200251601462806642922879501593269543121758868149038102495464918292691135492310267942549669817286285364203329045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2a4819956f532e2
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1707414589542 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (508828081008124627340182213291177184536731140259040886922918832968237677699015925760424918059594448456243297538436674195571871216059782877760106479457181541537156490602593673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 99443678964681134283277964683558131820142748745448268575565522360354520535745600359166529898151927081161931352682807990110735836009472368596441062090110968901416527748661248 rfl
  have hInt13 : (508828081008124627340182213291177184536731140259040886922918832968237677699015925760424918059594448456243297538436674195571871216059782877760106479457181541537156490602593673 : Int) * 1099511627776 < ((1707414589542 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 228222720885722666905042323968884543316743120063462516851711943586068472484362322584648806343671079049641825728485955117911911544233655476041744549606426631098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G030082F04AtanPositive.lo) = N3.frac (1707414589542) 1099511627776 := root129_rdn_cert (1707414589542 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1707414589544 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (508828081008422638196434483482119813213109876429817278113802200251601462806642922879501593269543121758868149038102495464918292691135492310267942549669817286285364203329045111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 99443680767130477633649663824635984887255879935655776243666464869558482554495339660083526037013246818200038162480452583144379430454391958820409601857478847319828135344603135 rfl
  have hInt17 : (508828081008422638196434483482119813213109876429817278113802200251601462806642922879501593269543121758868149038102495464918292691135492310267942549669817286285364203329045111 : Int) * 1099511627776 ≤ (1707414589544 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 228222719083273323554670624827806690249629988873255009183611001076864510465612583283731810204809759312603718918688310524878267949788735885817776009839058752680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G030082F04AtanPositive.hi) = N3.frac (1707414589544) 1099511627776 := root129_rup_cert (1707414589544 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082F04AtanValue.lo = N3.frac (853707294771) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G030082F04AtanValue.hi = N3.frac (213426823693) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1707414589542 : Int) * 549755813888 = (853707294771 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082F04AtanPositive.lo) = q11EdgeS001G030082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1707414589544 : Int) * 137438953472 = (213426823693 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082F04AtanPositive.hi) = q11EdgeS001G030082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082F04 : EV := ⟨⟨((7277069339995 : Rat) / 1099511627776), ((7277069340235 : Rat) / 1099511627776)⟩, ⟨((2123736460495 : Rat) / 1099511627776), ((4247472921059 : Rat) / 2199023255552)⟩, ⟨((853707294771 : Rat) / 549755813888), ((213426823693 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G030082F04AtU_exact : edge q11EdgeS001G030082F04U q11EdgeS001G030082Y = q11EdgeS001G030082F04 := by
  refine q11Edge082_exact q11EdgeS001G030082F04U q11EdgeS001G030082Y q11EdgeS001G030082F04LogArgument q11EdgeS001G030082F04AtanArgument q11EdgeS001G030082F04LogValue q11EdgeS001G030082F04AtanValue q11EdgeS001G030082F04
    q11EdgeS001G030082F04LogArgument_exact q11EdgeS001G030082F04AtanArgument_exact q11EdgeS001G030082F04LogValue_exact q11EdgeS001G030082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082F04U = N3.frac (1383828616504727172061) (200585915790318445000) := rfl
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
  have hInt18 : (0 : Int) * 200585915790318445000 ≤ (1383828616504727172061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1383828616504727172061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082F04LogValue.lo = N3.frac (2123736460495) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G030082F04LogValue.hi = N3.frac (4247472921059) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2123736460495 : Int) * (1099511627776 : Int) = (2123736460495 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F04LogValue.lo) = N3.frac (2123736460495) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4247472921059 : Int) * (2199023255552 : Int) = (4247472921059 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F04LogValue.hi) = N3.frac (4247472921059) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082F04AtanValue.lo = N3.frac (853707294771) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G030082F04AtanValue.hi = N3.frac (213426823693) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2123736460495 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1024224832719 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F04LogValue.lo) - (1 : Rat)) = N3.frac (1024224832719) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1383828616504727172061 : Int) * (1024224832719 : Int) * (220546546779552694963347128320000 : Int) = (1417351633251319390276911655463859 : Int) * 200585915790318445000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F04LogValue.lo) - (1 : Rat))) = N3.frac (1417351633251319390276911655463859) (220546546779552694963347128320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (853707294771 : Int) * (172301989671525542940114944 : Int) = (33067175454214843350046875 : Int) * 40117183158063689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082F04AtanValue.lo) = N3.frac (33067175454214843350046875) (172301989671525542940114944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220546546779552694963347128320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1417351633251319390276911655463859 : Int) * 172301989671525542940114944 + (33067175454214843350046875 : Int) * 220546546779552694963347128320000) * (220546546779552694963347128320000 : Int) = (1459677617832714389764971655463859 : Int) * 220546546779552694963347128320000 * 172301989671525542940114944 := rfl
  have hBridge57 : ((q11EdgeS001G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F04AtanValue.lo)) = N3.frac (1459677617832714389764971655463859) (220546546779552694963347128320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4247472921059 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2048449665507 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F04LogValue.hi) - (1 : Rat)) = N3.frac (2048449665507) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1383828616504727172061 : Int) * (2048449665507 : Int) * (441093093559105389926694256640000 : Int) = (2834703266598122955092649485799927 : Int) * 200585915790318445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F04LogValue.hi) - (1 : Rat))) = N3.frac (2834703266598122955092649485799927) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43075497417881385735028736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (213426823693 : Int) * (43075497417881385735028736 : Int) = (8266793863563394242953125 : Int) * 40117183158063689 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082F04AtanValue.hi) = N3.frac (8266793863563394242953125) (43075497417881385735028736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43075497417881385735028736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2834703266598122955092649485799927 : Int) * 43075497417881385735028736 + (8266793863563394242953125 : Int) * 441093093559105389926694256640000) * (441093093559105389926694256640000 : Int) = (2919355235761012112140489485799927 : Int) * 441093093559105389926694256640000 * 43075497417881385735028736 := rfl
  have hBridge77 : ((q11EdgeS001G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F04AtanValue.hi)) = N3.frac (2919355235761012112140489485799927) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220546546779552694963347128320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7277069339995 : Int) * 220546546779552694963347128320000 ≤ (1459677617832714389764971655463859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 185921256734451165868080270147584 rfl
  have hInt80 : (1459677617832714389764971655463859 : Int) * 1099511627776 < ((7277069339995 : Int)+1) * 220546546779552694963347128320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34625290045101529095266858172415 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F04AtanValue.lo))) = N3.frac (7277069339995) 1099511627776 := root129_rdn_cert (7277069339995 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441093093559105389926694256640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7277069340235 : Int)-1) * 441093093559105389926694256640000 < (2919355235761012112140489485799927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45578779719162337409099578212351 rfl
  have hInt84 : (2919355235761012112140489485799927 : Int) * 1099511627776 ≤ (7277069340235 : Int) * 441093093559105389926694256640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 395514313839943052517594678427648 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F04AtanValue.hi))) = N3.frac (7277069340235) 1099511627776 := root129_rup_cert (7277069340235 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082F04.g.lo = N3.frac (7277069339995) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7277069339995 : Int) * 1099511627776 = (7277069339995 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F04AtanValue.lo))) = q11EdgeS001G030082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082F04.g.hi = N3.frac (7277069340235) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7277069340235 : Int) * 1099511627776 = (7277069340235 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082F04AtanValue.hi))) = q11EdgeS001G030082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082F04.l.lo = N3.frac (2123736460495) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2123736460495 : Int) * 1099511627776 = (2123736460495 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F04LogValue.lo) = q11EdgeS001G030082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082F04.l.hi = N3.frac (4247472921059) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4247472921059 : Int) * 2199023255552 = (4247472921059 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082F04LogValue.hi) = q11EdgeS001G030082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082F04.a.lo = N3.frac (853707294771) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (853707294771 : Int) * 549755813888 = (853707294771 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G030082F04AtanValue.lo = q11EdgeS001G030082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082F04.a.hi = N3.frac (213426823693) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (213426823693 : Int) * 137438953472 = (213426823693 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G030082F04AtanValue.hi = q11EdgeS001G030082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082F04_exact : edge (q11EdgeS001G030082X + frequencyEdge 4) q11EdgeS001G030082Y = q11EdgeS001G030082F04 := by
  rw [q11EdgeS001G030082F04U_exact]
  exact q11EdgeS001G030082F04AtU_exact

end Li2Lean.P0.Q11Data
end
