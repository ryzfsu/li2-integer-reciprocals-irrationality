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
def q11EdgeS001G030082P04U : Rat := ((330752558605555335811 : Rat) / 200585915790318445000)
def q11EdgeS001G030082P04LogArgument : Rat := ((110011775223323108511671773805172979027721 : Rat) / 40234709613440722488007594507218025000000)
def q11EdgeS001G030082P04AtanArgument : Rat := ((330752558605555335811 : Rat) / 24789517930000000000)
theorem q11EdgeS001G030082P04U_exact : q11EdgeS001G030082X - pinnedEdge 4 = q11EdgeS001G030082P04U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 32 - (24 : Int) * 200585915790318445000) * (200585915790318445000 : Int) = (330752558605555335811 : Int) * 200585915790318445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G030082X - pinnedEdge 4) = N3.frac (330752558605555335811) (200585915790318445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082P04U = N3.frac (330752558605555335811) (200585915790318445000) := rfl
  have hInt9 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (330752558605555335811 : Int) * 200585915790318445000 = (330752558605555335811 : Int) * 200585915790318445000 := rfl
  have hBridge12 : (q11EdgeS001G030082X - pinnedEdge 4) = q11EdgeS001G030082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082P04LogArgument_exact : q11EdgeS001G030082P04U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082P04LogArgument := by
  have hBridge1 : q11EdgeS001G030082P04U = N3.frac (330752558605555335811) (200585915790318445000) := rfl
  have hInt2 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (330752558605555335811 : Int) * (330752558605555335811 : Int) * (40234709613440722488007594507218025000000 : Int) = (109397255024121317026771773805172979027721 : Int) * 200585915790318445000 * 200585915790318445000 := rfl
  have hBridge6 : (q11EdgeS001G030082P04U * q11EdgeS001G030082P04U) = N3.frac (109397255024121317026771773805172979027721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04U ^ 2) = (q11EdgeS001G030082P04U * q11EdgeS001G030082P04U) := pow_two q11EdgeS001G030082P04U
  have hBridge8 : (q11EdgeS001G030082P04U ^ 2) = N3.frac (109397255024121317026771773805172979027721) (40234709613440722488007594507218025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((109397255024121317026771773805172979027721 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 40234709613440722488007594507218025000000) * (40234709613440722488007594507218025000000 : Int) = (110011775223323108511671773805172979027721 : Int) * 40234709613440722488007594507218025000000 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082P04U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (110011775223323108511671773805172979027721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082P04LogArgument = N3.frac (110011775223323108511671773805172979027721) (40234709613440722488007594507218025000000) := rfl
  have hInt23 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (110011775223323108511671773805172979027721 : Int) * 40234709613440722488007594507218025000000 = (110011775223323108511671773805172979027721 : Int) * 40234709613440722488007594507218025000000 := rfl
  have hBridge26 : ((q11EdgeS001G030082P04U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082P04AtanArgument_exact : q11EdgeS001G030082P04U / q11EdgeS001G030082Y = q11EdgeS001G030082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G030082P04U = N3.frac (330752558605555335811) (200585915790318445000) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (330752558605555335811 : Int) * 40117183158063689 * (24789517930000000000 : Int) = (330752558605555335811 : Int) * 200585915790318445000 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082P04U / q11EdgeS001G030082Y) = N3.frac (330752558605555335811) (24789517930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082P04AtanArgument = N3.frac (330752558605555335811) (24789517930000000000) := rfl
  have hInt10 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (330752558605555335811 : Int) * 24789517930000000000 = (330752558605555335811 : Int) * 24789517930000000000 := rfl
  have hBridge13 : (q11EdgeS001G030082P04U / q11EdgeS001G030082Y) = q11EdgeS001G030082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082P04LogK : Int := 2
def q11EdgeS001G030082P04LogDown : Rat := ((187896264215 : Rat) / 274877906944)
def q11EdgeS001G030082P04LogUp : Rat := ((751585056861 : Rat) / 1099511627776)
def q11EdgeS001G030082P04LogY : Rat := ((-86981642729 : Rat) / 462774171159)
theorem q11EdgeS001G030082P04LogK_exact : logRed q11EdgeS001G030082P04LogArgument = q11EdgeS001G030082P04LogK := by
  have hBridge1 : q11EdgeS001G030082P04LogArgument = N3.frac (110011775223323108511671773805172979027721) (40234709613440722488007594507218025000000) := rfl
  have hInt2 : (40234709613440722488007594507218025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10563322912211816150663832878111020917319 : Int) * 110011775223323108511671773805172979027721 + (28882771045063535623842149391879751356246 : Int) * 40234709613440722488007594507218025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082P04LogArgument.num = (110011775223323108511671773805172979027721 : Int) ∧ q11EdgeS001G030082P04LogArgument.den = (40234709613440722488007594507218025000000 : Nat) := N3.canonical hInt2 (-10563322912211816150663832878111020917319) (28882771045063535623842149391879751356246) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 110011775223323108511671773805172979027721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (110011775223323108511671773805172979027721 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 110011775223323108511671773805172979027721 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40234709613440722488007594507218025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40234709613440722488007594507218025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40234709613440722488007594507218025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (160938838453762889952030378028872100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110011775223323108511671773805172979027721 : Int) * 1 * (160938838453762889952030378028872100000000 : Int) = (110011775223323108511671773805172979027721 : Int) * 40234709613440722488007594507218025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082P04LogArgument / pow2z (2 : Int)) = N3.frac (110011775223323108511671773805172979027721) (160938838453762889952030378028872100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (160938838453762889952030378028872100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160938838453762889952030378028872099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (110011775223323108511671773805172979027721 : Int) * 3 ≤ (4 : Int) * 160938838453762889952030378028872100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 313720028145082234273106190699969462916837 rfl
  have hBridge42 : (q11EdgeS001G030082P04LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (160938838453762889952030378028872100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160938838453762889952030378028872099999999 rfl
  have hInt45 : (2 : Int) * 160938838453762889952030378028872100000000 ≤ (110011775223323108511671773805172979027721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8157648762443545630954565357774737083163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G030082P04LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G030082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082P04LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 110011775223323108511671773805172979027721 : Int) - (Nat.log2 40234709613440722488007594507218025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G030082P04LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G030082P04LogDown_exact : rdn (q11EdgeS001G030082P04LogArgument / pow2z q11EdgeS001G030082P04LogK) = q11EdgeS001G030082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G030082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P04LogArgument = N3.frac (110011775223323108511671773805172979027721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160938838453762889952030378028872100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110011775223323108511671773805172979027721 : Int) * 1 * (160938838453762889952030378028872100000000 : Int) = (110011775223323108511671773805172979027721 : Int) * 40234709613440722488007594507218025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P04LogArgument / pow2z q11EdgeS001G030082P04LogK) = N3.frac (110011775223323108511671773805172979027721) (160938838453762889952030378028872100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160938838453762889952030378028872100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751585056860 : Int) * 160938838453762889952030378028872100000000 ≤ (110011775223323108511671773805172979027721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69680834109838368281887659853020537578496 rfl
  have hInt18 : (110011775223323108511671773805172979027721 : Int) * 1099511627776 < ((751585056860 : Int)+1) * 160938838453762889952030378028872100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91258004343924521670142718175851562421503 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082P04LogArgument / pow2z q11EdgeS001G030082P04LogK)) = N3.frac (751585056860) 1099511627776 := root129_rdn_cert (751585056860 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P04LogDown = N3.frac (187896264215) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751585056860 : Int) * 274877906944 = (187896264215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082P04LogArgument / pow2z q11EdgeS001G030082P04LogK)) = q11EdgeS001G030082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P04LogUp_exact : rup (q11EdgeS001G030082P04LogArgument / pow2z q11EdgeS001G030082P04LogK) = q11EdgeS001G030082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G030082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P04LogArgument = N3.frac (110011775223323108511671773805172979027721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160938838453762889952030378028872100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (110011775223323108511671773805172979027721 : Int) * 1 * (160938838453762889952030378028872100000000 : Int) = (110011775223323108511671773805172979027721 : Int) * 40234709613440722488007594507218025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P04LogArgument / pow2z q11EdgeS001G030082P04LogK) = N3.frac (110011775223323108511671773805172979027721) (160938838453762889952030378028872100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160938838453762889952030378028872100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751585056861 : Int)-1) * 160938838453762889952030378028872100000000 < (110011775223323108511671773805172979027721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69680834109838368281887659853020537578495 rfl
  have hInt18 : (110011775223323108511671773805172979027721 : Int) * 1099511627776 ≤ (751585056861 : Int) * 160938838453762889952030378028872100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91258004343924521670142718175851562421504 rfl
  have hBridge19 : (rup (q11EdgeS001G030082P04LogArgument / pow2z q11EdgeS001G030082P04LogK)) = N3.frac (751585056861) 1099511627776 := root129_rup_cert (751585056861 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P04LogUp = N3.frac (751585056861) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751585056861 : Int) * 1099511627776 = (751585056861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082P04LogArgument / pow2z q11EdgeS001G030082P04LogK)) = q11EdgeS001G030082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P04LogY_exact : logCoordinate q11EdgeS001G030082P04LogDown = q11EdgeS001G030082P04LogY := by
  have hBridge1 : q11EdgeS001G030082P04LogDown = N3.frac (187896264215) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187896264215 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-86981642729 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082P04LogDown - (1 : Rat)) = N3.frac (-86981642729) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((187896264215 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (462774171159 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082P04LogDown + (1 : Rat)) = N3.frac (462774171159) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-86981642729 : Int) * 274877906944 * (462774171159 : Int) = (-86981642729 : Int) * 274877906944 * (462774171159 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082P04LogDown - (1 : Rat)) / (q11EdgeS001G030082P04LogDown + (1 : Rat))) = N3.frac (-86981642729) (462774171159) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082P04LogDown = ((q11EdgeS001G030082P04LogDown - (1 : Rat)) / (q11EdgeS001G030082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082P04LogDown = N3.frac (-86981642729) (462774171159) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hInt23 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-86981642729 : Int) * 462774171159 = (-86981642729 : Int) * 462774171159 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082P04LogDown = q11EdgeS001G030082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082P04LogH0 : Rat := ((175527878855956380698902687469897099254165687363099884244823020989515480959269994999015109727160624496713938919179650252 : Rat) / 173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385)
def q11EdgeS001G030082P04LogH1 : Rat := ((275826261197997433141376951578853766285595024572738062704867591261208877798744487158854887488587 : Rat) / 809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585)
def q11EdgeS001G030082P04LogH2 : Rat := ((775944328036054233625523862461922971275566342993708082804908414240790112 : Rat) / 3781598346762924544566066631496867494899880838263443837398350645904260785)
def q11EdgeS001G030082P04LogH3 : Rat := ((518772441105467911720141369276812061898404944151 : Rat) / 3531564737720618527606762127121672039800936501997)
def q11EdgeS001G030082P04LogH4 : Rat := ((269316835995268032060340 : Rat) / 2355759268410893701436091)
def q11EdgeS001G030082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P04LogP1 : Rat := ((7565806171835398567441 : Rat) / 214159933491899427403281)
def q11EdgeS001G030082P04LogP2 : Rat := ((57241423029782608515277245723304475025288481 : Rat) / 45864477113254786072815092560021714802609564961)
def q11EdgeS001G030082P04LogP3 : Rat := ((433077511643370179090726390500579094698435672909806810275158947121 : Rat) / 9822333368215388427444328912978876610129560618866087889346365314037041)
def q11EdgeS001G030082P04LogP4 : Rat := ((3276580510474526785019777339419489532335294524739539730650167231437857947144457271287361 : Rat) / 2103550260872272074779742844343085572342632499437267520746182367885747952689240074885678931521)
def q11EdgeS001G030082P04LogP5 : Rat := ((24789973048663755552962941922953840829616111330245321955102935506429383564197194279209873669221628281249413201 : Rat) / 450496183965273477929693723828832046115128287579939616790757418818511535437358615156024604644220931654123623649720401)
def q11EdgeS001G030082P04LogP6 : Rat := ((187556131091213433038397244103243025982257855087623110163059685211143257987494028013091005968810897049595268545943834200737274188641 : Rat) / 96478232796357457299981349863316116954132328557208997557372848970924151400810130611862061588433281861375268142136970745760876031193120035681)
theorem q11EdgeS001G030082P04LogH6_exact : hsum (q11EdgeS001G030082P04LogY ^ 2) 6 0 = q11EdgeS001G030082P04LogH6 := by
  have hBridge1 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hInt2 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86981642729 : Int) * (-86981642729 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 462774171159 * 462774171159 := rfl
  have hBridge6 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04LogY ^ 2) = (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) := pow_two q11EdgeS001G030082P04LogY
  have hBridge8 : (q11EdgeS001G030082P04LogY ^ 2) = N3.frac (7565806171835398567441) (214159933491899427403281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082P04LogH5_exact : hsum (q11EdgeS001G030082P04LogY ^ 2) 5 1 = q11EdgeS001G030082P04LogH5 := by
  have hBridge1 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hInt2 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86981642729 : Int) * (-86981642729 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 462774171159 * 462774171159 := rfl
  have hBridge6 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04LogY ^ 2) = (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) := pow_two q11EdgeS001G030082P04LogY
  have hBridge8 : (q11EdgeS001G030082P04LogY ^ 2) = N3.frac (7565806171835398567441) (214159933491899427403281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7565806171835398567441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 214159933491899427403281 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH6)) = q11EdgeS001G030082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P04LogY ^ 2) 5 0 q11EdgeS001G030082P04LogH6 q11EdgeS001G030082P04LogH5 q11EdgeS001G030082P04LogH6_exact hBridge32
theorem q11EdgeS001G030082P04LogH4_exact : hsum (q11EdgeS001G030082P04LogY ^ 2) 4 2 = q11EdgeS001G030082P04LogH4 := by
  have hBridge1 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hInt2 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86981642729 : Int) * (-86981642729 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 462774171159 * 462774171159 := rfl
  have hBridge6 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04LogY ^ 2) = (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) := pow_two q11EdgeS001G030082P04LogY
  have hBridge8 : (q11EdgeS001G030082P04LogY ^ 2) = N3.frac (7565806171835398567441) (214159933491899427403281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P04LogH4 = N3.frac (269316835995268032060340) (2355759268410893701436091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2355759268410893701436091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7565806171835398567441 : Int) * (1 : Int) * (2355759268410893701436091 : Int) = (7565806171835398567441 : Int) * 214159933491899427403281 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH5) = N3.frac (7565806171835398567441) (2355759268410893701436091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2355759268410893701436091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2355759268410893701436091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2355759268410893701436091 + (7565806171835398567441 : Int) * 9) * (2355759268410893701436091 : Int) = (269316835995268032060340 : Int) * 9 * 2355759268410893701436091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH5)) = N3.frac (269316835995268032060340) (2355759268410893701436091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2355759268410893701436091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2355759268410893701436091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (269316835995268032060340 : Int) * 2355759268410893701436091 = (269316835995268032060340 : Int) * 2355759268410893701436091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH5)) = q11EdgeS001G030082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P04LogY ^ 2) 4 1 q11EdgeS001G030082P04LogH5 q11EdgeS001G030082P04LogH4 q11EdgeS001G030082P04LogH5_exact hBridge32
theorem q11EdgeS001G030082P04LogH3_exact : hsum (q11EdgeS001G030082P04LogY ^ 2) 3 3 = q11EdgeS001G030082P04LogH3 := by
  have hBridge1 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hInt2 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86981642729 : Int) * (-86981642729 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 462774171159 * 462774171159 := rfl
  have hBridge6 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04LogY ^ 2) = (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) := pow_two q11EdgeS001G030082P04LogY
  have hBridge8 : (q11EdgeS001G030082P04LogY ^ 2) = N3.frac (7565806171835398567441) (214159933491899427403281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P04LogH3 = N3.frac (518772441105467911720141369276812061898404944151) (3531564737720618527606762127121672039800936501997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P04LogH4 = N3.frac (269316835995268032060340) (2355759268410893701436091) := rfl
  have hInt19 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2355759268410893701436091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (504509248245802646800966018160238862828705214571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7565806171835398567441 : Int) * (269316835995268032060340 : Int) * (504509248245802646800966018160238862828705214571 : Int) = (2037598979952180702739335873796171295671389940 : Int) * 214159933491899427403281 * 2355759268410893701436091 := rfl
  have hBridge23 : ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH4) = N3.frac (2037598979952180702739335873796171295671389940) (504509248245802646800966018160238862828705214571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (504509248245802646800966018160238862828705214571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3531564737720618527606762127121672039800936501997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 504509248245802646800966018160238862828705214571 + (2037598979952180702739335873796171295671389940 : Int) * 7) * (3531564737720618527606762127121672039800936501997 : Int) = (518772441105467911720141369276812061898404944151 : Int) * 7 * 504509248245802646800966018160238862828705214571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH4)) = N3.frac (518772441105467911720141369276812061898404944151) (3531564737720618527606762127121672039800936501997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3531564737720618527606762127121672039800936501997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3531564737720618527606762127121672039800936501997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (518772441105467911720141369276812061898404944151 : Int) * 3531564737720618527606762127121672039800936501997 = (518772441105467911720141369276812061898404944151 : Int) * 3531564737720618527606762127121672039800936501997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH4)) = q11EdgeS001G030082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P04LogY ^ 2) 3 2 q11EdgeS001G030082P04LogH4 q11EdgeS001G030082P04LogH3 q11EdgeS001G030082P04LogH4_exact hBridge32
theorem q11EdgeS001G030082P04LogH2_exact : hsum (q11EdgeS001G030082P04LogY ^ 2) 2 4 = q11EdgeS001G030082P04LogH2 := by
  have hBridge1 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hInt2 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86981642729 : Int) * (-86981642729 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 462774171159 * 462774171159 := rfl
  have hBridge6 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04LogY ^ 2) = (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) := pow_two q11EdgeS001G030082P04LogY
  have hBridge8 : (q11EdgeS001G030082P04LogY ^ 2) = N3.frac (7565806171835398567441) (214159933491899427403281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P04LogH2 = N3.frac (775944328036054233625523862461922971275566342993708082804908414240790112) (3781598346762924544566066631496867494899880838263443837398350645904260785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P04LogH3 = N3.frac (518772441105467911720141369276812061898404944151) (3531564737720618527606762127121672039800936501997) := rfl
  have hInt19 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3531564737720618527606762127121672039800936501997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (756319669352584908913213326299373498979976167652688767479670129180852157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7565806171835398567441 : Int) * (518772441105467911720141369276812061898404944151 : Int) * (756319669352584908913213326299373498979976167652688767479670129180852157 : Int) = (3924931736693864942462107232509894459118035068203863065047657011987591 : Int) * 214159933491899427403281 * 3531564737720618527606762127121672039800936501997 := rfl
  have hBridge23 : ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH3) = N3.frac (3924931736693864942462107232509894459118035068203863065047657011987591) (756319669352584908913213326299373498979976167652688767479670129180852157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (756319669352584908913213326299373498979976167652688767479670129180852157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3781598346762924544566066631496867494899880838263443837398350645904260785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 756319669352584908913213326299373498979976167652688767479670129180852157 + (3924931736693864942462107232509894459118035068203863065047657011987591 : Int) * 5) * (3781598346762924544566066631496867494899880838263443837398350645904260785 : Int) = (775944328036054233625523862461922971275566342993708082804908414240790112 : Int) * 5 * 756319669352584908913213326299373498979976167652688767479670129180852157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH3)) = N3.frac (775944328036054233625523862461922971275566342993708082804908414240790112) (3781598346762924544566066631496867494899880838263443837398350645904260785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3781598346762924544566066631496867494899880838263443837398350645904260785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3781598346762924544566066631496867494899880838263443837398350645904260785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (775944328036054233625523862461922971275566342993708082804908414240790112 : Int) * 3781598346762924544566066631496867494899880838263443837398350645904260785 = (775944328036054233625523862461922971275566342993708082804908414240790112 : Int) * 3781598346762924544566066631496867494899880838263443837398350645904260785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH3)) = q11EdgeS001G030082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P04LogY ^ 2) 2 3 q11EdgeS001G030082P04LogH3 q11EdgeS001G030082P04LogH2 q11EdgeS001G030082P04LogH3_exact hBridge32
theorem q11EdgeS001G030082P04LogH1_exact : hsum (q11EdgeS001G030082P04LogY ^ 2) 1 5 = q11EdgeS001G030082P04LogH1 := by
  have hBridge1 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hInt2 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86981642729 : Int) * (-86981642729 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 462774171159 * 462774171159 := rfl
  have hBridge6 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04LogY ^ 2) = (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) := pow_two q11EdgeS001G030082P04LogY
  have hBridge8 : (q11EdgeS001G030082P04LogY ^ 2) = N3.frac (7565806171835398567441) (214159933491899427403281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P04LogH1 = N3.frac (275826261197997433141376951578853766285595024572738062704867591261208877798744487158854887488587) (809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P04LogH2 = N3.frac (775944328036054233625523862461922971275566342993708082804908414240790112) (3781598346762924544566066631496867494899880838263443837398350645904260785) := rfl
  have hInt19 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3781598346762924544566066631496867494899880838263443837398350645904260785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7565806171835398567441 : Int) * (775944328036054233625523862461922971275566342993708082804908414240790112 : Int) * (809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585 : Int) = (5870644386055850211309953221491117834957187144955397542440854049204557203625344215192757943392 : Int) * 214159933491899427403281 * 3781598346762924544566066631496867494899880838263443837398350645904260785 := rfl
  have hBridge23 : ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH2) = N3.frac (5870644386055850211309953221491117834957187144955397542440854049204557203625344215192757943392) (809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585 + (5870644386055850211309953221491117834957187144955397542440854049204557203625344215192757943392 : Int) * 3) * (809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585 : Int) = (275826261197997433141376951578853766285595024572738062704867591261208877798744487158854887488587 : Int) * 3 * 809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH2)) = N3.frac (275826261197997433141376951578853766285595024572738062704867591261208877798744487158854887488587) (809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (275826261197997433141376951578853766285595024572738062704867591261208877798744487158854887488587 : Int) * 809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585 = (275826261197997433141376951578853766285595024572738062704867591261208877798744487158854887488587 : Int) * 809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH2)) = q11EdgeS001G030082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P04LogY ^ 2) 1 4 q11EdgeS001G030082P04LogH2 q11EdgeS001G030082P04LogH1 q11EdgeS001G030082P04LogH2_exact hBridge32
theorem q11EdgeS001G030082P04LogH0_exact : hsum (q11EdgeS001G030082P04LogY ^ 2) 0 6 = q11EdgeS001G030082P04LogH0 := by
  have hBridge1 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hInt2 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-86981642729 : Int) * (-86981642729 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 462774171159 * 462774171159 := rfl
  have hBridge6 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04LogY ^ 2) = (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) := pow_two q11EdgeS001G030082P04LogY
  have hBridge8 : (q11EdgeS001G030082P04LogY ^ 2) = N3.frac (7565806171835398567441) (214159933491899427403281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P04LogH0 = N3.frac (175527878855956380698902687469897099254165687363099884244823020989515480959269994999015109727160624496713938919179650252) (173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P04LogH1 = N3.frac (275826261197997433141376951578853766285595024572738062704867591261208877798744487158854887488587) (809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585) := rfl
  have hInt19 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (7565806171835398567441 : Int) * (275826261197997433141376951578853766285595024572738062704867591261208877798744487158854887488587 : Int) * (173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385 : Int) = (2086848029326091695970603795796761499841296644823131780381414744388539815886928163945636939135565809876343814037295867 : Int) * 214159933491899427403281 * 809866850435824748790200995072087945351913512283347995487280211636012961785357428830986388635585 := rfl
  have hBridge23 : ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH1) = N3.frac (2086848029326091695970603795796761499841296644823131780381414744388539815886928163945636939135565809876343814037295867) (173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385 + (2086848029326091695970603795796761499841296644823131780381414744388539815886928163945636939135565809876343814037295867 : Int) * 1) * (173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385 : Int) = (175527878855956380698902687469897099254165687363099884244823020989515480959269994999015109727160624496713938919179650252 : Int) * 1 * 173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH1)) = N3.frac (175527878855956380698902687469897099254165687363099884244823020989515480959269994999015109727160624496713938919179650252) (173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175527878855956380698902687469897099254165687363099884244823020989515480959269994999015109727160624496713938919179650252 : Int) * 173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385 = (175527878855956380698902687469897099254165687363099884244823020989515480959269994999015109727160624496713938919179650252 : Int) * 173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P04LogY ^ 2) * q11EdgeS001G030082P04LogH1)) = q11EdgeS001G030082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P04LogY ^ 2) 0 5 q11EdgeS001G030082P04LogH1 q11EdgeS001G030082P04LogH0 q11EdgeS001G030082P04LogH1_exact hBridge32
theorem q11EdgeS001G030082P04LogP0_exact : (q11EdgeS001G030082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P04LogP0 := by
  have hBridge1 : q11EdgeS001G030082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082P04LogP1_exact : (q11EdgeS001G030082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P04LogP1 := by
  have hBridge1 : q11EdgeS001G030082P04LogP1 = N3.frac (7565806171835398567441) (214159933491899427403281) := rfl
  have hBridge2 : q11EdgeS001G030082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hInt4 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86981642729 : Int) * (-86981642729 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 462774171159 * 462774171159 := rfl
  have hBridge8 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P04LogY ^ 2) = (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) := pow_two q11EdgeS001G030082P04LogY
  have hBridge10 : (q11EdgeS001G030082P04LogY ^ 2) = N3.frac (7565806171835398567441) (214159933491899427403281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (7565806171835398567441 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 1 * 214159933491899427403281 := rfl
  have hBridge15 : (q11EdgeS001G030082P04LogP0 * (q11EdgeS001G030082P04LogY ^ 2)) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7565806171835398567441 : Int) * 214159933491899427403281 = (7565806171835398567441 : Int) * 214159933491899427403281 := rfl
  have hBridge19 : (q11EdgeS001G030082P04LogP0 * (q11EdgeS001G030082P04LogY ^ 2)) = q11EdgeS001G030082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P04LogY ^ 2) 0 q11EdgeS001G030082P04LogP0 q11EdgeS001G030082P04LogP1 q11EdgeS001G030082P04LogP0_exact hBridge19
theorem q11EdgeS001G030082P04LogP2_exact : (q11EdgeS001G030082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P04LogP2 := by
  have hBridge1 : q11EdgeS001G030082P04LogP2 = N3.frac (57241423029782608515277245723304475025288481) (45864477113254786072815092560021714802609564961) := rfl
  have hBridge2 : q11EdgeS001G030082P04LogP1 = N3.frac (7565806171835398567441) (214159933491899427403281) := rfl
  have hBridge3 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hInt4 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86981642729 : Int) * (-86981642729 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 462774171159 * 462774171159 := rfl
  have hBridge8 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P04LogY ^ 2) = (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) := pow_two q11EdgeS001G030082P04LogY
  have hBridge10 : (q11EdgeS001G030082P04LogY ^ 2) = N3.frac (7565806171835398567441) (214159933491899427403281) := hBridge9.trans hBridge8
  have hInt11 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45864477113254786072815092560021714802609564961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7565806171835398567441 : Int) * (7565806171835398567441 : Int) * (45864477113254786072815092560021714802609564961 : Int) = (57241423029782608515277245723304475025288481 : Int) * 214159933491899427403281 * 214159933491899427403281 := rfl
  have hBridge15 : (q11EdgeS001G030082P04LogP1 * (q11EdgeS001G030082P04LogY ^ 2)) = N3.frac (57241423029782608515277245723304475025288481) (45864477113254786072815092560021714802609564961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45864477113254786072815092560021714802609564961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45864477113254786072815092560021714802609564961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57241423029782608515277245723304475025288481 : Int) * 45864477113254786072815092560021714802609564961 = (57241423029782608515277245723304475025288481 : Int) * 45864477113254786072815092560021714802609564961 := rfl
  have hBridge19 : (q11EdgeS001G030082P04LogP1 * (q11EdgeS001G030082P04LogY ^ 2)) = q11EdgeS001G030082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P04LogY ^ 2) 1 q11EdgeS001G030082P04LogP1 q11EdgeS001G030082P04LogP2 q11EdgeS001G030082P04LogP1_exact hBridge19
theorem q11EdgeS001G030082P04LogP3_exact : (q11EdgeS001G030082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P04LogP3 := by
  have hBridge1 : q11EdgeS001G030082P04LogP3 = N3.frac (433077511643370179090726390500579094698435672909806810275158947121) (9822333368215388427444328912978876610129560618866087889346365314037041) := rfl
  have hBridge2 : q11EdgeS001G030082P04LogP2 = N3.frac (57241423029782608515277245723304475025288481) (45864477113254786072815092560021714802609564961) := rfl
  have hBridge3 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hInt4 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86981642729 : Int) * (-86981642729 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 462774171159 * 462774171159 := rfl
  have hBridge8 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P04LogY ^ 2) = (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) := pow_two q11EdgeS001G030082P04LogY
  have hBridge10 : (q11EdgeS001G030082P04LogY ^ 2) = N3.frac (7565806171835398567441) (214159933491899427403281) := hBridge9.trans hBridge8
  have hInt11 : (45864477113254786072815092560021714802609564961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9822333368215388427444328912978876610129560618866087889346365314037041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57241423029782608515277245723304475025288481 : Int) * (7565806171835398567441 : Int) * (9822333368215388427444328912978876610129560618866087889346365314037041 : Int) = (433077511643370179090726390500579094698435672909806810275158947121 : Int) * 45864477113254786072815092560021714802609564961 * 214159933491899427403281 := rfl
  have hBridge15 : (q11EdgeS001G030082P04LogP2 * (q11EdgeS001G030082P04LogY ^ 2)) = N3.frac (433077511643370179090726390500579094698435672909806810275158947121) (9822333368215388427444328912978876610129560618866087889346365314037041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9822333368215388427444328912978876610129560618866087889346365314037041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9822333368215388427444328912978876610129560618866087889346365314037041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (433077511643370179090726390500579094698435672909806810275158947121 : Int) * 9822333368215388427444328912978876610129560618866087889346365314037041 = (433077511643370179090726390500579094698435672909806810275158947121 : Int) * 9822333368215388427444328912978876610129560618866087889346365314037041 := rfl
  have hBridge19 : (q11EdgeS001G030082P04LogP2 * (q11EdgeS001G030082P04LogY ^ 2)) = q11EdgeS001G030082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P04LogY ^ 2) 2 q11EdgeS001G030082P04LogP2 q11EdgeS001G030082P04LogP3 q11EdgeS001G030082P04LogP2_exact hBridge19
theorem q11EdgeS001G030082P04LogP4_exact : (q11EdgeS001G030082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P04LogP4 := by
  have hBridge1 : q11EdgeS001G030082P04LogP4 = N3.frac (3276580510474526785019777339419489532335294524739539730650167231437857947144457271287361) (2103550260872272074779742844343085572342632499437267520746182367885747952689240074885678931521) := rfl
  have hBridge2 : q11EdgeS001G030082P04LogP3 = N3.frac (433077511643370179090726390500579094698435672909806810275158947121) (9822333368215388427444328912978876610129560618866087889346365314037041) := rfl
  have hBridge3 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hInt4 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86981642729 : Int) * (-86981642729 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 462774171159 * 462774171159 := rfl
  have hBridge8 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P04LogY ^ 2) = (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) := pow_two q11EdgeS001G030082P04LogY
  have hBridge10 : (q11EdgeS001G030082P04LogY ^ 2) = N3.frac (7565806171835398567441) (214159933491899427403281) := hBridge9.trans hBridge8
  have hInt11 : (9822333368215388427444328912978876610129560618866087889346365314037041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2103550260872272074779742844343085572342632499437267520746182367885747952689240074885678931521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (433077511643370179090726390500579094698435672909806810275158947121 : Int) * (7565806171835398567441 : Int) * (2103550260872272074779742844343085572342632499437267520746182367885747952689240074885678931521 : Int) = (3276580510474526785019777339419489532335294524739539730650167231437857947144457271287361 : Int) * 9822333368215388427444328912978876610129560618866087889346365314037041 * 214159933491899427403281 := rfl
  have hBridge15 : (q11EdgeS001G030082P04LogP3 * (q11EdgeS001G030082P04LogY ^ 2)) = N3.frac (3276580510474526785019777339419489532335294524739539730650167231437857947144457271287361) (2103550260872272074779742844343085572342632499437267520746182367885747952689240074885678931521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2103550260872272074779742844343085572342632499437267520746182367885747952689240074885678931521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2103550260872272074779742844343085572342632499437267520746182367885747952689240074885678931521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3276580510474526785019777339419489532335294524739539730650167231437857947144457271287361 : Int) * 2103550260872272074779742844343085572342632499437267520746182367885747952689240074885678931521 = (3276580510474526785019777339419489532335294524739539730650167231437857947144457271287361 : Int) * 2103550260872272074779742844343085572342632499437267520746182367885747952689240074885678931521 := rfl
  have hBridge19 : (q11EdgeS001G030082P04LogP3 * (q11EdgeS001G030082P04LogY ^ 2)) = q11EdgeS001G030082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P04LogY ^ 2) 3 q11EdgeS001G030082P04LogP3 q11EdgeS001G030082P04LogP4 q11EdgeS001G030082P04LogP3_exact hBridge19
theorem q11EdgeS001G030082P04LogP5_exact : (q11EdgeS001G030082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P04LogP5 := by
  have hBridge1 : q11EdgeS001G030082P04LogP5 = N3.frac (24789973048663755552962941922953840829616111330245321955102935506429383564197194279209873669221628281249413201) (450496183965273477929693723828832046115128287579939616790757418818511535437358615156024604644220931654123623649720401) := rfl
  have hBridge2 : q11EdgeS001G030082P04LogP4 = N3.frac (3276580510474526785019777339419489532335294524739539730650167231437857947144457271287361) (2103550260872272074779742844343085572342632499437267520746182367885747952689240074885678931521) := rfl
  have hBridge3 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hInt4 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86981642729 : Int) * (-86981642729 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 462774171159 * 462774171159 := rfl
  have hBridge8 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P04LogY ^ 2) = (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) := pow_two q11EdgeS001G030082P04LogY
  have hBridge10 : (q11EdgeS001G030082P04LogY ^ 2) = N3.frac (7565806171835398567441) (214159933491899427403281) := hBridge9.trans hBridge8
  have hInt11 : (2103550260872272074779742844343085572342632499437267520746182367885747952689240074885678931521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (450496183965273477929693723828832046115128287579939616790757418818511535437358615156024604644220931654123623649720401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3276580510474526785019777339419489532335294524739539730650167231437857947144457271287361 : Int) * (7565806171835398567441 : Int) * (450496183965273477929693723828832046115128287579939616790757418818511535437358615156024604644220931654123623649720401 : Int) = (24789973048663755552962941922953840829616111330245321955102935506429383564197194279209873669221628281249413201 : Int) * 2103550260872272074779742844343085572342632499437267520746182367885747952689240074885678931521 * 214159933491899427403281 := rfl
  have hBridge15 : (q11EdgeS001G030082P04LogP4 * (q11EdgeS001G030082P04LogY ^ 2)) = N3.frac (24789973048663755552962941922953840829616111330245321955102935506429383564197194279209873669221628281249413201) (450496183965273477929693723828832046115128287579939616790757418818511535437358615156024604644220931654123623649720401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (450496183965273477929693723828832046115128287579939616790757418818511535437358615156024604644220931654123623649720401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (450496183965273477929693723828832046115128287579939616790757418818511535437358615156024604644220931654123623649720401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24789973048663755552962941922953840829616111330245321955102935506429383564197194279209873669221628281249413201 : Int) * 450496183965273477929693723828832046115128287579939616790757418818511535437358615156024604644220931654123623649720401 = (24789973048663755552962941922953840829616111330245321955102935506429383564197194279209873669221628281249413201 : Int) * 450496183965273477929693723828832046115128287579939616790757418818511535437358615156024604644220931654123623649720401 := rfl
  have hBridge19 : (q11EdgeS001G030082P04LogP4 * (q11EdgeS001G030082P04LogY ^ 2)) = q11EdgeS001G030082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P04LogY ^ 2) 4 q11EdgeS001G030082P04LogP4 q11EdgeS001G030082P04LogP5 q11EdgeS001G030082P04LogP4_exact hBridge19
theorem q11EdgeS001G030082P04LogP6_exact : (q11EdgeS001G030082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P04LogP6 := by
  have hBridge1 : q11EdgeS001G030082P04LogP6 = N3.frac (187556131091213433038397244103243025982257855087623110163059685211143257987494028013091005968810897049595268545943834200737274188641) (96478232796357457299981349863316116954132328557208997557372848970924151400810130611862061588433281861375268142136970745760876031193120035681) := rfl
  have hBridge2 : q11EdgeS001G030082P04LogP5 = N3.frac (24789973048663755552962941922953840829616111330245321955102935506429383564197194279209873669221628281249413201) (450496183965273477929693723828832046115128287579939616790757418818511535437358615156024604644220931654123623649720401) := rfl
  have hBridge3 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hInt4 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-86981642729 : Int) * (-86981642729 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 462774171159 * 462774171159 := rfl
  have hBridge8 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P04LogY ^ 2) = (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) := pow_two q11EdgeS001G030082P04LogY
  have hBridge10 : (q11EdgeS001G030082P04LogY ^ 2) = N3.frac (7565806171835398567441) (214159933491899427403281) := hBridge9.trans hBridge8
  have hInt11 : (450496183965273477929693723828832046115128287579939616790757418818511535437358615156024604644220931654123623649720401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (96478232796357457299981349863316116954132328557208997557372848970924151400810130611862061588433281861375268142136970745760876031193120035681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24789973048663755552962941922953840829616111330245321955102935506429383564197194279209873669221628281249413201 : Int) * (7565806171835398567441 : Int) * (96478232796357457299981349863316116954132328557208997557372848970924151400810130611862061588433281861375268142136970745760876031193120035681 : Int) = (187556131091213433038397244103243025982257855087623110163059685211143257987494028013091005968810897049595268545943834200737274188641 : Int) * 450496183965273477929693723828832046115128287579939616790757418818511535437358615156024604644220931654123623649720401 * 214159933491899427403281 := rfl
  have hBridge15 : (q11EdgeS001G030082P04LogP5 * (q11EdgeS001G030082P04LogY ^ 2)) = N3.frac (187556131091213433038397244103243025982257855087623110163059685211143257987494028013091005968810897049595268545943834200737274188641) (96478232796357457299981349863316116954132328557208997557372848970924151400810130611862061588433281861375268142136970745760876031193120035681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96478232796357457299981349863316116954132328557208997557372848970924151400810130611862061588433281861375268142136970745760876031193120035681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (96478232796357457299981349863316116954132328557208997557372848970924151400810130611862061588433281861375268142136970745760876031193120035681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187556131091213433038397244103243025982257855087623110163059685211143257987494028013091005968810897049595268545943834200737274188641 : Int) * 96478232796357457299981349863316116954132328557208997557372848970924151400810130611862061588433281861375268142136970745760876031193120035681 = (187556131091213433038397244103243025982257855087623110163059685211143257987494028013091005968810897049595268545943834200737274188641 : Int) * 96478232796357457299981349863316116954132328557208997557372848970924151400810130611862061588433281861375268142136970745760876031193120035681 := rfl
  have hBridge19 : (q11EdgeS001G030082P04LogP5 * (q11EdgeS001G030082P04LogY ^ 2)) = q11EdgeS001G030082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P04LogY ^ 2) 5 q11EdgeS001G030082P04LogP5 q11EdgeS001G030082P04LogP6 q11EdgeS001G030082P04LogP5_exact hBridge19
def q11EdgeS001G030082P04LogPositive : QI := ⟨((276487965949 : Rat) / 274877906944), ((138243983183 : Rat) / 137438953472)⟩
theorem q11EdgeS001G030082P04LogPositive_exact : logPos q11EdgeS001G030082P04LogArgument q11EdgeS001G030082P04LogK = q11EdgeS001G030082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082P04LogArgument q11EdgeS001G030082P04LogK q11EdgeS001G030082P04LogDown q11EdgeS001G030082P04LogUp q11EdgeS001G030082P04LogY q11EdgeS001G030082P04LogH0 q11EdgeS001G030082P04LogP6 q11EdgeS001G030082P04LogPositive
    q11EdgeS001G030082P04LogDown_exact q11EdgeS001G030082P04LogUp_exact q11EdgeS001G030082P04LogY_exact q11EdgeS001G030082P04LogH0_exact q11EdgeS001G030082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P04LogDown = N3.frac (187896264215) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G030082P04LogUp = N3.frac (751585056861) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082P04LogY = N3.frac (-86981642729) (462774171159) := rfl
  have hBridge7 : q11EdgeS001G030082P04LogH0 = N3.frac (175527878855956380698902687469897099254165687363099884244823020989515480959269994999015109727160624496713938919179650252) (173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385) := rfl
  have hBridge8 : q11EdgeS001G030082P04LogP6 = N3.frac (187556131091213433038397244103243025982257855087623110163059685211143257987494028013091005968810897049595268545943834200737274188641) (96478232796357457299981349863316116954132328557208997557372848970924151400810130611862061588433281861375268142136970745760876031193120035681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (187896264215 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 187896264214 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (462774171159 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 462774171158 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-86981642729 : Int) * 1 < (0 : Int) * 462774171159 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86981642728 rfl
  have hBridge16 : q11EdgeS001G030082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G030082P04LogY) = N3.frac (86981642729) (462774171159) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-86981642729) (462774171159))
  have hInt18 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (80264029285756400618256527543050619279259425282668196794510174949843258370370074531834776623661401434323601017623088509224224182215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-86981642729 : Int) * (175527878855956380698902687469897099254165687363099884244823020989515480959269994999015109727160624496713938919179650252 : Int) * (80264029285756400618256527543050619279259425282668196794510174949843258370370074531834776623661401434323601017623088509224224182215 : Int) = (-15267703247627991159559864883844534429719292183187864229324451979544503619613824905653948981160618107569697269582412743986638817708 : Int) * 462774171159 * 173441030826630289002932083674100337754324390718276752464441606245126941143383066835069472788025058686837595105142354385 := rfl
  have hBridge22 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogH0) = N3.frac (-15267703247627991159559864883844534429719292183187864229324451979544503619613824905653948981160618107569697269582412743986638817708) (80264029285756400618256527543050619279259425282668196794510174949843258370370074531834776623661401434323601017623088509224224182215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (80264029285756400618256527543050619279259425282668196794510174949843258370370074531834776623661401434323601017623088509224224182215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (80264029285756400618256527543050619279259425282668196794510174949843258370370074531834776623661401434323601017623088509224224182215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-15267703247627991159559864883844534429719292183187864229324451979544503619613824905653948981160618107569697269582412743986638817708 : Int) * (80264029285756400618256527543050619279259425282668196794510174949843258370370074531834776623661401434323601017623088509224224182215 : Int) = (-30535406495255982319119729767689068859438584366375728458648903959089007239227649811307897962321236215139394539164825487973277635416 : Int) * 1 * 80264029285756400618256527543050619279259425282668196794510174949843258370370074531834776623661401434323601017623088509224224182215 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogH0)) = N3.frac (-30535406495255982319119729767689068859438584366375728458648903959089007239227649811307897962321236215139394539164825487973277635416) (80264029285756400618256527543050619279259425282668196794510174949843258370370074531834776623661401434323601017623088509224224182215) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (96478232796357457299981349863316116954132328557208997557372848970924151400810130611862061588433281861375268142136970745760876031193120035681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44647634217219373136287603209154113962654895968069060158950475732049910254765336995034999085224222994768168450338814439920519518145145554375471281124279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86981642729 : Int) * (187556131091213433038397244103243025982257855087623110163059685211143257987494028013091005968810897049595268545943834200737274188641 : Int) * (44647634217219373136287603209154113962654895968069060158950475732049910254765336995034999085224222994768168450338814439920519518145145554375471281124279 : Int) = (16313940386209415743631434025366486876249617043985488358007066472538867795905281094655799616142315964129895842712097908548940851869684812041289 : Int) * 462774171159 * 96478232796357457299981349863316116954132328557208997557372848970924151400810130611862061588433281861375268142136970745760876031193120035681 := rfl
  have hBridge32 : ((-q11EdgeS001G030082P04LogY) * q11EdgeS001G030082P04LogP6) = N3.frac (16313940386209415743631434025366486876249617043985488358007066472538867795905281094655799616142315964129895842712097908548940851869684812041289) (44647634217219373136287603209154113962654895968069060158950475732049910254765336995034999085224222994768168450338814439920519518145145554375471281124279) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (462774171159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-86981642729 : Int) * (-86981642729 : Int) * (214159933491899427403281 : Int) = (7565806171835398567441 : Int) * 462774171159 * 462774171159 := rfl
  have hBridge37 : (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) = N3.frac (7565806171835398567441) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G030082P04LogY ^ 2) = (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogY) := pow_two q11EdgeS001G030082P04LogY
  have hBridge39 : (q11EdgeS001G030082P04LogY ^ 2) = N3.frac (7565806171835398567441) (214159933491899427403281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 214159933491899427403281 - (7565806171835398567441 : Int) * 1) * (214159933491899427403281 : Int) = (206594127320064028835840 : Int) * 1 * 214159933491899427403281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G030082P04LogY ^ 2)) = N3.frac (206594127320064028835840) (214159933491899427403281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (44647634217219373136287603209154113962654895968069060158950475732049910254765336995034999085224222994768168450338814439920519518145145554375471281124279 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (214159933491899427403281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (43070330092163391439449377705650654655307092905953824620098825112189966857186919707978416536142105730542130213111398851005956911194544150103154292162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (206594127320064028835840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (16313940386209415743631434025366486876249617043985488358007066472538867795905281094655799616142315964129895842712097908548940851869684812041289 : Int) * 214159933491899427403281 * (43070330092163391439449377705650654655307092905953824620098825112189966857186919707978416536142105730542130213111398851005956911194544150103154292162560 : Int) = (16313940386209415743631434025366486876249617043985488358007066472538867795905281094655799616142315964129895842712097908548940851869684812041289 : Int) * 44647634217219373136287603209154113962654895968069060158950475732049910254765336995034999085224222994768168450338814439920519518145145554375471281124279 * (206594127320064028835840 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G030082P04LogY) * q11EdgeS001G030082P04LogP6) / ((1 : Rat) - (q11EdgeS001G030082P04LogY ^ 2))) = N3.frac (16313940386209415743631434025366486876249617043985488358007066472538867795905281094655799616142315964129895842712097908548940851869684812041289) (43070330092163391439449377705650654655307092905953824620098825112189966857186919707978416536142105730542130213111398851005956911194544150103154292162560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (43070330092163391439449377705650654655307092905953824620098825112189966857186919707978416536142105730542130213111398851005956911194544150103154292162560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (21535165046081695719724688852825327327653546452976912310049412556094983428593459853989208268071052865271065106555699425502978455597272075051577146081280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (16313940386209415743631434025366486876249617043985488358007066472538867795905281094655799616142315964129895842712097908548940851869684812041289 : Int) * (21535165046081695719724688852825327327653546452976912310049412556094983428593459853989208268071052865271065106555699425502978455597272075051577146081280 : Int) = (16313940386209415743631434025366486876249617043985488358007066472538867795905281094655799616142315964129895842712097908548940851869684812041289 : Int) * 1 * 43070330092163391439449377705650654655307092905953824620098825112189966857186919707978416536142105730542130213111398851005956911194544150103154292162560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G030082P04LogY) * q11EdgeS001G030082P04LogP6) / ((1 : Rat) - (q11EdgeS001G030082P04LogY ^ 2)))) = N3.frac (16313940386209415743631434025366486876249617043985488358007066472538867795905281094655799616142315964129895842712097908548940851869684812041289) (21535165046081695719724688852825327327653546452976912310049412556094983428593459853989208268071052865271065106555699425502978455597272075051577146081280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G030082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G030082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G030082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G030082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((751585056861 : Int) * 274877906944 - (187896264215 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G030082P04LogUp - q11EdgeS001G030082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751585056860 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (187896264215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (751585056860 : Int) = (1 : Int) * 1099511627776 * (187896264215 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G030082P04LogUp - q11EdgeS001G030082P04LogDown) / q11EdgeS001G030082P04LogDown) = N3.frac (1) (751585056860) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (80264029285756400618256527543050619279259425282668196794510174949843258370370074531834776623661401434323601017623088509224224182215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (21535165046081695719724688852825327327653546452976912310049412556094983428593459853989208268071052865271065106555699425502978455597272075051577146081280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (150746155322571870038072821969777291293574825170838386170345887892664884000154218977924457876497370056897455745889895978520849189180904525361040022568960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-30535406495255982319119729767689068859438584366375728458648903959089007239227649811307897962321236215139394539164825487973277635416 : Int) * 21535165046081695719724688852825327327653546452976912310049412556094983428593459853989208268071052865271065106555699425502978455597272075051577146081280 - (16313940386209415743631434025366486876249617043985488358007066472538867795905281094655799616142315964129895842712097908548940851869684812041289 : Int) * 80264029285756400618256527543050619279259425282668196794510174949843258370370074531834776623661401434323601017623088509224224182215) * (150746155322571870038072821969777291293574825170838386170345887892664884000154218977924457876497370056897455745889895978520849189180904525361040022568960 : Int) = (-57349415180114169373990298723425841575653613652235975865142197430010607850437449295902303354840772565220101966281050049381027411030888999934564542780927 : Int) * 80264029285756400618256527543050619279259425282668196794510174949843258370370074531834776623661401434323601017623088509224224182215 * 21535165046081695719724688852825327327653546452976912310049412556094983428593459853989208268071052865271065106555699425502978455597272075051577146081280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P04LogY) * q11EdgeS001G030082P04LogP6) / ((1 : Rat) - (q11EdgeS001G030082P04LogY ^ 2))))) = N3.frac (-57349415180114169373990298723425841575653613652235975865142197430010607850437449295902303354840772565220101966281050049381027411030888999934564542780927) (150746155322571870038072821969777291293574825170838386170345887892664884000154218977924457876497370056897455745889895978520849189180904525361040022568960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G030082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (150746155322571870038072821969777291293574825170838386170345887892664884000154218977924457876497370056897455745889895978520849189180904525361040022568960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14376273662812411311919481465318421487195475117763365380320156850115288162246152780334897792482125287713761877621640775539479178350534870658973696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-57349415180114169373990298723425841575653613652235975865142197430010607850437449295902303354840772565220101966281050049381027411030888999934564542780927 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 150746155322571870038072821969777291293574825170838386170345887892664884000154218977924457876497370056897455745889895978520849189180904525361040022568960) * (14376273662812411311919481465318421487195475117763365380320156850115288162246152780334897792482125287713761877621640775539479178350534870658973696000000000000000000000 : Int) = (14460480680853881828831132323068476060599982482147703808113466860169747346970963355609213900378120061464722187994775717923533594298817990657321215698541747781199831089 : Int) * 150746155322571870038072821969777291293574825170838386170345887892664884000154218977924457876497370056897455745889895978520849189180904525361040022568960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P04LogY) * q11EdgeS001G030082P04LogP6) / ((1 : Rat) - (q11EdgeS001G030082P04LogY ^ 2))))) + ((q11EdgeS001G030082P04LogK : Rat) * L2.lo)) = N3.frac (14460480680853881828831132323068476060599982482147703808113466860169747346970963355609213900378120061464722187994775717923533594298817990657321215698541747781199831089) (14376273662812411311919481465318421487195475117763365380320156850115288162246152780334897792482125287713761877621640775539479178350534870658973696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (80264029285756400618256527543050619279259425282668196794510174949843258370370074531834776623661401434323601017623088509224224182215 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (21535165046081695719724688852825327327653546452976912310049412556094983428593459853989208268071052865271065106555699425502978455597272075051577146081280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (50248718440857290012690940656592430431191608390279462056781962630888294666718072992641485958832456685632485248629965326173616396393634841787013340856320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-30535406495255982319119729767689068859438584366375728458648903959089007239227649811307897962321236215139394539164825487973277635416 : Int) * 21535165046081695719724688852825327327653546452976912310049412556094983428593459853989208268071052865271065106555699425502978455597272075051577146081280 + (16313940386209415743631434025366486876249617043985488358007066472538867795905281094655799616142315964129895842712097908548940851869684812041289 : Int) * 80264029285756400618256527543050619279259425282668196794510174949843258370370074531834776623661401434323601017623088509224224182215) * (50248718440857290012690940656592430431191608390279462056781962630888294666718072992641485958832456685632485248629965326173616396393634841787013340856320 : Int) = (-19116471650573001322352826104195255073507599128247112416448453472637225744964433384409456009886525979742559489487502750470552230448572357919659058067627 : Int) * 80264029285756400618256527543050619279259425282668196794510174949843258370370074531834776623661401434323601017623088509224224182215 * 21535165046081695719724688852825327327653546452976912310049412556094983428593459853989208268071052865271065106555699425502978455597272075051577146081280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P04LogY) * q11EdgeS001G030082P04LogP6) / ((1 : Rat) - (q11EdgeS001G030082P04LogY ^ 2))))) = N3.frac (-19116471650573001322352826104195255073507599128247112416448453472637225744964433384409456009886525979742559489487502750470552230448572357919659058067627) (50248718440857290012690940656592430431191608390279462056781962630888294666718072992641485958832456685632485248629965326173616396393634841787013340856320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (50248718440857290012690940656592430431191608390279462056781962630888294666718072992641485958832456685632485248629965326173616396393634841787013340856320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751585056860 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (10049743688171458002538188131318486086238321678055892411356392526177658933343614598528297191766491337126497049725993065234723279278726968357402668171264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-19116471650573001322352826104195255073507599128247112416448453472637225744964433384409456009886525979742559489487502750470552230448572357919659058067627 : Int) * 751585056860 + (1 : Int) * 50248718440857290012690940656592430431191608390279462056781962630888294666718072992641485958832456685632485248629965326173616396393634841787013340856320) * (10049743688171458002538188131318486086238321678055892411356392526177658933343614598528297191766491337126497049725993065234723279278726968357402668171264 : Int) = (-3823294330101228865456649682248870710552732406812982577439942700894408999320205358674790393229423969224668367465968046501319426073166343110968484783343 : Int) * 50248718440857290012690940656592430431191608390279462056781962630888294666718072992641485958832456685632485248629965326173616396393634841787013340856320 * 751585056860 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P04LogY) * q11EdgeS001G030082P04LogP6) / ((1 : Rat) - (q11EdgeS001G030082P04LogY ^ 2))))) + ((q11EdgeS001G030082P04LogUp - q11EdgeS001G030082P04LogDown) / q11EdgeS001G030082P04LogDown)) = N3.frac (-3823294330101228865456649682248870710552732406812982577439942700894408999320205358674790393229423969224668367465968046501319426073166343110968484783343) (10049743688171458002538188131318486086238321678055892411356392526177658933343614598528297191766491337126497049725993065234723279278726968357402668171264) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G030082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (10049743688171458002538188131318486086238321678055892411356392526177658933343614598528297191766491337126497049725993065234723279278726968357402668171264 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4792091220937470437306493821772807162398491705921121793440052283371762720748717593444965930827375095904587292540546925179826392783511623552991232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3823294330101228865456649682248870710552732406812982577439942700894408999320205358674790393229423969224668367465968046501319426073166343110968484783343 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 10049743688171458002538188131318486086238321678055892411356392526177658933343614598528297191766491337126497049725993065234723279278726968357402668171264) * (4792091220937470437306493821772807162398491705921121793440052283371762720748717593444965930827375095904587292540546925179826392783511623552991232000000000000000000000 : Int) = (4820160234218156697525227224613076152630985435040343553832183609982480353480952879819191232440586016353297255834980758792524418931959386791928338372938948512551499077 : Int) * 10049743688171458002538188131318486086238321678055892411356392526177658933343614598528297191766491337126497049725993065234723279278726968357402668171264 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P04LogY) * q11EdgeS001G030082P04LogP6) / ((1 : Rat) - (q11EdgeS001G030082P04LogY ^ 2))))) + ((q11EdgeS001G030082P04LogUp - q11EdgeS001G030082P04LogDown) / q11EdgeS001G030082P04LogDown)) + ((q11EdgeS001G030082P04LogK : Rat) * L2.hi)) = N3.frac (4820160234218156697525227224613076152630985435040343553832183609982480353480952879819191232440586016353297255834980758792524418931959386791928338372938948512551499077) (4792091220937470437306493821772807162398491705921121793440052283371762720748717593444965930827375095904587292540546925179826392783511623552991232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14376273662812411311919481465318421487195475117763365380320156850115288162246152780334897792482125287713761877621640775539479178350534870658973696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1105951863796 : Int) * 14376273662812411311919481465318421487195475117763365380320156850115288162246152780334897792482125287713761877621640775539479178350534870658973696000000000000000000000 ≤ (14460480680853881828831132323068476060599982482147703808113466860169747346970963355609213900378120061464722187994775717923533594298817990657321215698541747781199831089 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 318421688162071111483050125444902675170145265132055559811124628953072990786325091740191713620175407574055586665556289404629041603056280664131996399062571002640728064 rfl
  have hInt115 : (14460480680853881828831132323068476060599982482147703808113466860169747346970963355609213900378120061464722187994775717923533594298817990657321215698541747781199831089 : Int) * 1099511627776 < ((1105951863796 : Int)+1) * 14376273662812411311919481465318421487195475117763365380320156850115288162246152780334897792482125287713761877621640775539479178350534870658973696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14057851974650340200436431339873518812025329852631309820509032221162215171459827688594706078861949880139706290956084486134850136747478589994841699600937428997359271935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P04LogY) * q11EdgeS001G030082P04LogP6) / ((1 : Rat) - (q11EdgeS001G030082P04LogY ^ 2))))) + ((q11EdgeS001G030082P04LogK : Rat) * L2.lo))) = N3.frac (1105951863796) 1099511627776 := root129_rdn_cert (1105951863796 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4792091220937470437306493821772807162398491705921121793440052283371762720748717593444965930827375095904587292540546925179826392783511623552991232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1105951865464 : Int)-1) * 4792091220937470437306493821772807162398491705921121793440052283371762720748717593444965930827375095904587292540546925179826392783511623552991232000000000000000000000 < (4820160234218156697525227224613076152630985435040343553832183609982480353480952879819191232440586016353297255834980758792524418931959386791928338372938948512551499077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1690171374667825285073805333162729195157798915642904893091219747137810166125760719560601704650373623571231672690462286700375584341460878290406212105352717181231562751 rfl
  have hInt119 : (4820160234218156697525227224613076152630985435040343553832183609982480353480952879819191232440586016353297255834980758792524418931959386791928338372938948512551499077 : Int) * 1099511627776 ≤ (1105951865464 : Int) * 4792091220937470437306493821772807162398491705921121793440052283371762720748717593444965930827375095904587292540546925179826392783511623552991232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3101919846269645152232688488610077967240692790278216900348832536233952554622956873884364226177001472333355619850084638479450808442050745262585019894647282818768437248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P04LogY) * q11EdgeS001G030082P04LogP6) / ((1 : Rat) - (q11EdgeS001G030082P04LogY ^ 2))))) + ((q11EdgeS001G030082P04LogUp - q11EdgeS001G030082P04LogDown) / q11EdgeS001G030082P04LogDown)) + ((q11EdgeS001G030082P04LogK : Rat) * L2.hi))) = N3.frac (1105951865464) 1099511627776 := root129_rup_cert (1105951865464 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G030082P04LogPositive.lo = N3.frac (276487965949) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G030082P04LogPositive.hi = N3.frac (138243983183) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1105951863796 : Int) * 274877906944 = (276487965949 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P04LogY) * q11EdgeS001G030082P04LogP6) / ((1 : Rat) - (q11EdgeS001G030082P04LogY ^ 2))))) + ((q11EdgeS001G030082P04LogK : Rat) * L2.lo))) = q11EdgeS001G030082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1105951865464 : Int) * 137438953472 = (138243983183 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G030082P04LogY * q11EdgeS001G030082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P04LogY) * q11EdgeS001G030082P04LogP6) / ((1 : Rat) - (q11EdgeS001G030082P04LogY ^ 2))))) + ((q11EdgeS001G030082P04LogUp - q11EdgeS001G030082P04LogDown) / q11EdgeS001G030082P04LogDown)) + ((q11EdgeS001G030082P04LogK : Rat) * L2.hi))) = q11EdgeS001G030082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G030082P04LogValue : QI := ⟨((276487965949 : Rat) / 274877906944), ((138243983183 : Rat) / 137438953472)⟩
theorem q11EdgeS001G030082P04LogValue_exact : logI q11EdgeS001G030082P04LogArgument = q11EdgeS001G030082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082P04LogArgument q11EdgeS001G030082P04LogK q11EdgeS001G030082P04LogPositive q11EdgeS001G030082P04LogValue q11EdgeS001G030082P04LogK_exact q11EdgeS001G030082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P04LogArgument = N3.frac (110011775223323108511671773805172979027721) (40234709613440722488007594507218025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt7 : (0 : Int) * 40234709613440722488007594507218025000000 < (110011775223323108511671773805172979027721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110011775223323108511671773805172979027720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P04LogPositive.lo = N3.frac (276487965949) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G030082P04LogPositive.hi = N3.frac (138243983183) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G030082P04LogValue.lo = N3.frac (276487965949) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G030082P04LogValue.hi = N3.frac (138243983183) (137438953472) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (276487965949 : Int) * 274877906944 = (276487965949 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G030082P04LogPositive.lo = q11EdgeS001G030082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138243983183 : Int) * 137438953472 = (138243983183 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G030082P04LogPositive.hi = q11EdgeS001G030082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082P04AtanMagnitude : Rat := ((330752558605555335811 : Rat) / 24789517930000000000)
def q11EdgeS001G030082P04AtanReduced : Rat := ((24789517930000000000 : Rat) / 330752558605555335811)
def q11EdgeS001G030082P04AtanRatio : Rat := ((24789517930000000000 : Rat) / 330752558605555335811)
def q11EdgeS001G030082P04AtanDown : Rat := ((41203556105 : Rat) / 549755813888)
def q11EdgeS001G030082P04AtanUp : Rat := ((82407112211 : Rat) / 1099511627776)
def q11EdgeS001G030082P04AtanIndex : Nat := 0
theorem q11EdgeS001G030082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082P04AtanArgument = q11EdgeS001G030082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082P04AtanArgument = N3.frac (330752558605555335811) (24789517930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (0 : Int) * 24789517930000000000 ≤ (330752558605555335811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330752558605555335811 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082P04AtanMagnitude = N3.frac (330752558605555335811) (24789517930000000000) := rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (330752558605555335811 : Int) * 24789517930000000000 = (330752558605555335811 : Int) * 24789517930000000000 := rfl
  have hBridge11 : q11EdgeS001G030082P04AtanArgument = q11EdgeS001G030082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082P04AtanMagnitude = q11EdgeS001G030082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G030082P04AtanMagnitude = N3.frac (330752558605555335811) (24789517930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (1 : Int) * 24789517930000000000 < (330752558605555335811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305963040675555335810 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (330752558605555335811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (330752558605555335811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24789517930000000000 * (330752558605555335811 : Int) = (24789517930000000000 : Int) * 1 * (330752558605555335811 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082P04AtanMagnitude) = N3.frac (24789517930000000000) (330752558605555335811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082P04AtanReduced = N3.frac (24789517930000000000) (330752558605555335811) := rfl
  have hInt14 : (330752558605555335811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (330752558605555335811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24789517930000000000 : Int) * 330752558605555335811 = (24789517930000000000 : Int) * 330752558605555335811 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082P04AtanMagnitude) = q11EdgeS001G030082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082P04AtanIndex_exact : atIdx q11EdgeS001G030082P04AtanReduced = q11EdgeS001G030082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G030082P04AtanReduced = N3.frac (24789517930000000000) (330752558605555335811) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (330752558605555335811 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 330752558605555335810 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24789517930000000000 : Int) * 8 < (1 : Int) * 330752558605555335811 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132436415165555335810 rfl
  have hBridge13 : q11EdgeS001G030082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082P04AtanIndex]
theorem q11EdgeS001G030082P04AtanRatio_exact : (q11EdgeS001G030082P04AtanReduced - (q11EdgeS001G030082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082P04AtanReduced * ((q11EdgeS001G030082P04AtanIndex : Rat) / 4)) = q11EdgeS001G030082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G030082P04AtanReduced = N3.frac (24789517930000000000) (330752558605555335811) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (330752558605555335811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (330752558605555335811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24789517930000000000 : Int) * 1 - (0 : Int) * 330752558605555335811) * (330752558605555335811 : Int) = (24789517930000000000 : Int) * 330752558605555335811 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082P04AtanReduced - ((q11EdgeS001G030082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (24789517930000000000) (330752558605555335811) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (330752558605555335811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24789517930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 330752558605555335811 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082P04AtanReduced * ((q11EdgeS001G030082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082P04AtanReduced * ((q11EdgeS001G030082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (330752558605555335811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (330752558605555335811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24789517930000000000 : Int) * 1 * (330752558605555335811 : Int) = (24789517930000000000 : Int) * 330752558605555335811 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P04AtanReduced - ((q11EdgeS001G030082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P04AtanReduced * ((q11EdgeS001G030082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24789517930000000000) (330752558605555335811) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082P04AtanRatio = N3.frac (24789517930000000000) (330752558605555335811) := rfl
  have hInt35 : (330752558605555335811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (330752558605555335811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24789517930000000000 : Int) * 330752558605555335811 = (24789517930000000000 : Int) * 330752558605555335811 := rfl
  have hBridge38 : ((q11EdgeS001G030082P04AtanReduced - ((q11EdgeS001G030082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P04AtanReduced * ((q11EdgeS001G030082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082P04AtanDown_exact : rdn q11EdgeS001G030082P04AtanRatio = q11EdgeS001G030082P04AtanDown := by
  have hBridge1 : q11EdgeS001G030082P04AtanRatio = N3.frac (24789517930000000000) (330752558605555335811) := rfl
  have hInt2 : 0 < (330752558605555335811 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82407112210 : Int) * 330752558605555335811 ≤ (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244038336138691647690 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 < ((82407112210 : Int)+1) * 330752558605555335811 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 86714222466863688120 rfl
  have hBridge5 : (rdn q11EdgeS001G030082P04AtanRatio) = N3.frac (82407112210) 1099511627776 := root129_rdn_cert (82407112210 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82407112210 : Int) * 549755813888 = (41203556105 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082P04AtanRatio) = q11EdgeS001G030082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082P04AtanUp_exact : rup q11EdgeS001G030082P04AtanRatio = q11EdgeS001G030082P04AtanUp := by
  have hBridge1 : q11EdgeS001G030082P04AtanRatio = N3.frac (24789517930000000000) (330752558605555335811) := rfl
  have hInt2 : 0 < (330752558605555335811 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82407112211 : Int)-1) * 330752558605555335811 < (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 244038336138691647689 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 ≤ (82407112211 : Int) * 330752558605555335811 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 86714222466863688121 rfl
  have hBridge5 : (rup q11EdgeS001G030082P04AtanRatio) = N3.frac (82407112211) 1099511627776 := root129_rup_cert (82407112211 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P04AtanUp = N3.frac (82407112211) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82407112211 : Int) * 1099511627776 = (82407112211 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082P04AtanRatio) = q11EdgeS001G030082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082P04AtanH0 : Rat := ((1744296561976292216855226955522779375923858384310258572578046429825319793448773379600710997798650192439115945972745477457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G030082P04AtanH1 : Rat := ((1920924419577631126738724282381929197529019324094150909920110410513916132878632094001014277390591 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G030082P04AtanH2 : Rat := ((19055211362980633997958892585609663157899601683781875439050183434169323637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G030082P04AtanH3 : Rat := ((9003713624667866316303007901565911963942663303839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G030082P04AtanH4 : Rat := ((3309266406618949285502759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G030082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P04AtanP1 : Rat := ((1697733035697882771025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G030082P04AtanP2 : Rat := ((2882297460499948495340006983843532579550625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G030082P04AtanP3 : Rat := ((4893371617398875914989297951399539904829438439038531424270640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G030082P04AtanP4 : Rat := ((8307638650804452156748596429821686967771760364146981714700728216792081493926937890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G030082P04AtanP5 : Rat := ((14104152586111305633886893765350085255338478758024646445261530091649908665172179102566632420877443369140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G030082P04AtanP6 : Rat := ((23945085785964890851386172903828057640446859121359825844274159567705660196787622898802544410462458417716292863420246347900390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G030082P04AtanH6_exact : hsum (-q11EdgeS001G030082P04AtanDown ^ 2) 6 0 = q11EdgeS001G030082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41203556105 : Int) * (41203556105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1697733035697882771025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04AtanDown ^ 2) = (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) := pow_two q11EdgeS001G030082P04AtanDown
  have hBridge8 : (q11EdgeS001G030082P04AtanDown ^ 2) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P04AtanDown ^ 2)) = N3.frac (-1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082P04AtanH5_exact : hsum (-q11EdgeS001G030082P04AtanDown ^ 2) 5 1 = q11EdgeS001G030082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41203556105 : Int) * (41203556105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1697733035697882771025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04AtanDown ^ 2) = (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) := pow_two q11EdgeS001G030082P04AtanDown
  have hBridge8 : (q11EdgeS001G030082P04AtanDown ^ 2) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P04AtanDown ^ 2)) = N3.frac (-1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1697733035697882771025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH6)) = q11EdgeS001G030082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P04AtanDown ^ 2) 5 0 q11EdgeS001G030082P04AtanH6 q11EdgeS001G030082P04AtanH5 q11EdgeS001G030082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_708af0c762e84658 : q11EdgeS001G030082P04AtanH4 = N3.frac (3309266406618949285502759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P04AtanH4_exact : hsum (-q11EdgeS001G030082P04AtanDown ^ 2) 4 2 = q11EdgeS001G030082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41203556105 : Int) * (41203556105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1697733035697882771025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04AtanDown ^ 2) = (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) := pow_two q11EdgeS001G030082P04AtanDown
  have hBridge8 : (q11EdgeS001G030082P04AtanDown ^ 2) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P04AtanDown ^ 2)) = N3.frac (-1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P04AtanH4 = N3.frac (3309266406618949285502759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_708af0c762e84658
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1697733035697882771025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1697733035697882771025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH5) = N3.frac (-1697733035697882771025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1697733035697882771025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3309266406618949285502759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH5)) = N3.frac (3309266406618949285502759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3309266406618949285502759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3309266406618949285502759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH5)) = q11EdgeS001G030082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P04AtanDown ^ 2) 4 1 q11EdgeS001G030082P04AtanH5 q11EdgeS001G030082P04AtanH4 q11EdgeS001G030082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_132eca0c88efd17a : q11EdgeS001G030082P04AtanH3 = N3.frac (9003713624667866316303007901565911963942663303839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P04AtanH3_exact : hsum (-q11EdgeS001G030082P04AtanDown ^ 2) 3 3 = q11EdgeS001G030082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41203556105 : Int) * (41203556105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1697733035697882771025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04AtanDown ^ 2) = (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) := pow_two q11EdgeS001G030082P04AtanDown
  have hBridge8 : (q11EdgeS001G030082P04AtanDown ^ 2) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P04AtanDown ^ 2)) = N3.frac (-1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P04AtanH3 = N3.frac (9003713624667866316303007901565911963942663303839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_132eca0c88efd17a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P04AtanH4 = N3.frac (3309266406618949285502759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_708af0c762e84658
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1697733035697882771025 : Int) * (3309266406618949285502759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5618250902442212868898857266584174311202757975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH4) = N3.frac (-5618250902442212868898857266584174311202757975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5618250902442212868898857266584174311202757975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9003713624667866316303007901565911963942663303839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH4)) = N3.frac (9003713624667866316303007901565911963942663303839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9003713624667866316303007901565911963942663303839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9003713624667866316303007901565911963942663303839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH4)) = q11EdgeS001G030082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P04AtanDown ^ 2) 3 2 q11EdgeS001G030082P04AtanH4 q11EdgeS001G030082P04AtanH3 q11EdgeS001G030082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c1941d27d4dab5d0 : q11EdgeS001G030082P04AtanH2 = N3.frac (19055211362980633997958892585609663157899601683781875439050183434169323637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P04AtanH2_exact : hsum (-q11EdgeS001G030082P04AtanDown ^ 2) 2 4 = q11EdgeS001G030082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41203556105 : Int) * (41203556105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1697733035697882771025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04AtanDown ^ 2) = (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) := pow_two q11EdgeS001G030082P04AtanDown
  have hBridge8 : (q11EdgeS001G030082P04AtanDown ^ 2) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P04AtanDown ^ 2)) = N3.frac (-1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P04AtanH2 = N3.frac (19055211362980633997958892585609663157899601683781875439050183434169323637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c1941d27d4dab5d0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P04AtanH3 = N3.frac (9003713624667866316303007901565911963942663303839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_132eca0c88efd17a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1697733035697882771025 : Int) * (9003713624667866316303007901565911963942663303839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-15285902064561764162050132924450279258974477414887218372066742840464975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH3) = N3.frac (-15285902064561764162050132924450279258974477414887218372066742840464975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-15285902064561764162050132924450279258974477414887218372066742840464975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19055211362980633997958892585609663157899601683781875439050183434169323637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH3)) = N3.frac (19055211362980633997958892585609663157899601683781875439050183434169323637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19055211362980633997958892585609663157899601683781875439050183434169323637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19055211362980633997958892585609663157899601683781875439050183434169323637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH3)) = q11EdgeS001G030082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P04AtanDown ^ 2) 2 3 q11EdgeS001G030082P04AtanH3 q11EdgeS001G030082P04AtanH2 q11EdgeS001G030082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6ef9b003c13f7db9 : q11EdgeS001G030082P04AtanH1 = N3.frac (1920924419577631126738724282381929197529019324094150909920110410513916132878632094001014277390591) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P04AtanH1_exact : hsum (-q11EdgeS001G030082P04AtanDown ^ 2) 1 5 = q11EdgeS001G030082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41203556105 : Int) * (41203556105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1697733035697882771025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04AtanDown ^ 2) = (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) := pow_two q11EdgeS001G030082P04AtanDown
  have hBridge8 : (q11EdgeS001G030082P04AtanDown ^ 2) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P04AtanDown ^ 2)) = N3.frac (-1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P04AtanH1 = N3.frac (1920924419577631126738724282381929197529019324094150909920110410513916132878632094001014277390591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6ef9b003c13f7db9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P04AtanH2 = N3.frac (19055211362980633997958892585609663157899601683781875439050183434169323637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c1941d27d4dab5d0
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1697733035697882771025 : Int) * (19055211362980633997958892585609663157899601683781875439050183434169323637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-6470132366627580422408585294502593382014834751109987961790415294414947806242777308767918243585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH2) = N3.frac (-6470132366627580422408585294502593382014834751109987961790415294414947806242777308767918243585) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-6470132366627580422408585294502593382014834751109987961790415294414947806242777308767918243585 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1920924419577631126738724282381929197529019324094150909920110410513916132878632094001014277390591 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH2)) = N3.frac (1920924419577631126738724282381929197529019324094150909920110410513916132878632094001014277390591) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1920924419577631126738724282381929197529019324094150909920110410513916132878632094001014277390591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1920924419577631126738724282381929197529019324094150909920110410513916132878632094001014277390591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH2)) = q11EdgeS001G030082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P04AtanDown ^ 2) 1 4 q11EdgeS001G030082P04AtanH2 q11EdgeS001G030082P04AtanH1 q11EdgeS001G030082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f939ea3ba15b35bc : q11EdgeS001G030082P04AtanH0 = N3.frac (1744296561976292216855226955522779375923858384310258572578046429825319793448773379600710997798650192439115945972745477457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P04AtanH0_exact : hsum (-q11EdgeS001G030082P04AtanDown ^ 2) 0 6 = q11EdgeS001G030082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (41203556105 : Int) * (41203556105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1697733035697882771025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P04AtanDown ^ 2) = (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) := pow_two q11EdgeS001G030082P04AtanDown
  have hBridge8 : (q11EdgeS001G030082P04AtanDown ^ 2) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P04AtanDown ^ 2)) = N3.frac (-1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P04AtanH0 = N3.frac (1744296561976292216855226955522779375923858384310258572578046429825319793448773379600710997798650192439115945972745477457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f939ea3ba15b35bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P04AtanH1 = N3.frac (1920924419577631126738724282381929197529019324094150909920110410513916132878632094001014277390591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6ef9b003c13f7db9
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1697733035697882771025 : Int) * (1920924419577631126738724282381929197529019324094150909920110410513916132878632094001014277390591 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-3261216846195725167773030998790183559038211813424918038796279239786458560670905436734539138005586061939618653342425775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH1) = N3.frac (-3261216846195725167773030998790183559038211813424918038796279239786458560670905436734539138005586061939618653342425775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-3261216846195725167773030998790183559038211813424918038796279239786458560670905436734539138005586061939618653342425775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1744296561976292216855226955522779375923858384310258572578046429825319793448773379600710997798650192439115945972745477457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH1)) = N3.frac (1744296561976292216855226955522779375923858384310258572578046429825319793448773379600710997798650192439115945972745477457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1744296561976292216855226955522779375923858384310258572578046429825319793448773379600710997798650192439115945972745477457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1744296561976292216855226955522779375923858384310258572578046429825319793448773379600710997798650192439115945972745477457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P04AtanDown ^ 2)) * q11EdgeS001G030082P04AtanH1)) = q11EdgeS001G030082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P04AtanDown ^ 2) 0 5 q11EdgeS001G030082P04AtanH1 q11EdgeS001G030082P04AtanH0 q11EdgeS001G030082P04AtanH1_exact hBridge33
theorem q11EdgeS001G030082P04AtanP0_exact : (q11EdgeS001G030082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G030082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6f4f78ee49cf5b5e : q11EdgeS001G030082P04AtanP1 = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P04AtanP1_exact : (q11EdgeS001G030082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G030082P04AtanP1 = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6f4f78ee49cf5b5e
  have hBridge2 : q11EdgeS001G030082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41203556105 : Int) * (41203556105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1697733035697882771025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P04AtanDown ^ 2) = (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) := pow_two q11EdgeS001G030082P04AtanDown
  have hBridge10 : (q11EdgeS001G030082P04AtanDown ^ 2) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1697733035697882771025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1697733035697882771025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P04AtanP0 * (q11EdgeS001G030082P04AtanDown ^ 2)) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1697733035697882771025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1697733035697882771025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P04AtanP0 * (q11EdgeS001G030082P04AtanDown ^ 2)) = q11EdgeS001G030082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P04AtanDown ^ 2) 0 q11EdgeS001G030082P04AtanP0 q11EdgeS001G030082P04AtanP1 q11EdgeS001G030082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c7e9dfc1a8b960a8 : q11EdgeS001G030082P04AtanP2 = N3.frac (2882297460499948495340006983843532579550625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P04AtanP2_exact : (q11EdgeS001G030082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G030082P04AtanP2 = N3.frac (2882297460499948495340006983843532579550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c7e9dfc1a8b960a8
  have hBridge2 : q11EdgeS001G030082P04AtanP1 = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6f4f78ee49cf5b5e
  have hBridge3 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41203556105 : Int) * (41203556105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1697733035697882771025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P04AtanDown ^ 2) = (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) := pow_two q11EdgeS001G030082P04AtanDown
  have hBridge10 : (q11EdgeS001G030082P04AtanDown ^ 2) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1697733035697882771025 : Int) * (1697733035697882771025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2882297460499948495340006983843532579550625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P04AtanP1 * (q11EdgeS001G030082P04AtanDown ^ 2)) = N3.frac (2882297460499948495340006983843532579550625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2882297460499948495340006983843532579550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2882297460499948495340006983843532579550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P04AtanP1 * (q11EdgeS001G030082P04AtanDown ^ 2)) = q11EdgeS001G030082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P04AtanDown ^ 2) 1 q11EdgeS001G030082P04AtanP1 q11EdgeS001G030082P04AtanP2 q11EdgeS001G030082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f2b2437c4b5f3578 : q11EdgeS001G030082P04AtanP3 = N3.frac (4893371617398875914989297951399539904829438439038531424270640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P04AtanP3_exact : (q11EdgeS001G030082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G030082P04AtanP3 = N3.frac (4893371617398875914989297951399539904829438439038531424270640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f2b2437c4b5f3578
  have hBridge2 : q11EdgeS001G030082P04AtanP2 = N3.frac (2882297460499948495340006983843532579550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_c7e9dfc1a8b960a8
  have hBridge3 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41203556105 : Int) * (41203556105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1697733035697882771025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P04AtanDown ^ 2) = (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) := pow_two q11EdgeS001G030082P04AtanDown
  have hBridge10 : (q11EdgeS001G030082P04AtanDown ^ 2) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2882297460499948495340006983843532579550625 : Int) * (1697733035697882771025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (4893371617398875914989297951399539904829438439038531424270640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P04AtanP2 * (q11EdgeS001G030082P04AtanDown ^ 2)) = N3.frac (4893371617398875914989297951399539904829438439038531424270640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4893371617398875914989297951399539904829438439038531424270640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (4893371617398875914989297951399539904829438439038531424270640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P04AtanP2 * (q11EdgeS001G030082P04AtanDown ^ 2)) = q11EdgeS001G030082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P04AtanDown ^ 2) 2 q11EdgeS001G030082P04AtanP2 q11EdgeS001G030082P04AtanP3 q11EdgeS001G030082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d4b5f1ddfebb06de : q11EdgeS001G030082P04AtanP4 = N3.frac (8307638650804452156748596429821686967771760364146981714700728216792081493926937890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P04AtanP4_exact : (q11EdgeS001G030082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G030082P04AtanP4 = N3.frac (8307638650804452156748596429821686967771760364146981714700728216792081493926937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d4b5f1ddfebb06de
  have hBridge2 : q11EdgeS001G030082P04AtanP3 = N3.frac (4893371617398875914989297951399539904829438439038531424270640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_f2b2437c4b5f3578
  have hBridge3 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41203556105 : Int) * (41203556105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1697733035697882771025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P04AtanDown ^ 2) = (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) := pow_two q11EdgeS001G030082P04AtanDown
  have hBridge10 : (q11EdgeS001G030082P04AtanDown ^ 2) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4893371617398875914989297951399539904829438439038531424270640625 : Int) * (1697733035697882771025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (8307638650804452156748596429821686967771760364146981714700728216792081493926937890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P04AtanP3 * (q11EdgeS001G030082P04AtanDown ^ 2)) = N3.frac (8307638650804452156748596429821686967771760364146981714700728216792081493926937890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8307638650804452156748596429821686967771760364146981714700728216792081493926937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (8307638650804452156748596429821686967771760364146981714700728216792081493926937890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P04AtanP3 * (q11EdgeS001G030082P04AtanDown ^ 2)) = q11EdgeS001G030082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P04AtanDown ^ 2) 3 q11EdgeS001G030082P04AtanP3 q11EdgeS001G030082P04AtanP4 q11EdgeS001G030082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_87a86e1ce3c8d08a : q11EdgeS001G030082P04AtanP5 = N3.frac (14104152586111305633886893765350085255338478758024646445261530091649908665172179102566632420877443369140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P04AtanP5_exact : (q11EdgeS001G030082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G030082P04AtanP5 = N3.frac (14104152586111305633886893765350085255338478758024646445261530091649908665172179102566632420877443369140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_87a86e1ce3c8d08a
  have hBridge2 : q11EdgeS001G030082P04AtanP4 = N3.frac (8307638650804452156748596429821686967771760364146981714700728216792081493926937890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_d4b5f1ddfebb06de
  have hBridge3 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41203556105 : Int) * (41203556105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1697733035697882771025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P04AtanDown ^ 2) = (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) := pow_two q11EdgeS001G030082P04AtanDown
  have hBridge10 : (q11EdgeS001G030082P04AtanDown ^ 2) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8307638650804452156748596429821686967771760364146981714700728216792081493926937890625 : Int) * (1697733035697882771025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (14104152586111305633886893765350085255338478758024646445261530091649908665172179102566632420877443369140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P04AtanP4 * (q11EdgeS001G030082P04AtanDown ^ 2)) = N3.frac (14104152586111305633886893765350085255338478758024646445261530091649908665172179102566632420877443369140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14104152586111305633886893765350085255338478758024646445261530091649908665172179102566632420877443369140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (14104152586111305633886893765350085255338478758024646445261530091649908665172179102566632420877443369140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P04AtanP4 * (q11EdgeS001G030082P04AtanDown ^ 2)) = q11EdgeS001G030082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P04AtanDown ^ 2) 4 q11EdgeS001G030082P04AtanP4 q11EdgeS001G030082P04AtanP5 q11EdgeS001G030082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_66b2bda7f972cae6 : q11EdgeS001G030082P04AtanP6 = N3.frac (23945085785964890851386172903828057640446859121359825844274159567705660196787622898802544410462458417716292863420246347900390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P04AtanP6_exact : (q11EdgeS001G030082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G030082P04AtanP6 = N3.frac (23945085785964890851386172903828057640446859121359825844274159567705660196787622898802544410462458417716292863420246347900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_66b2bda7f972cae6
  have hBridge2 : q11EdgeS001G030082P04AtanP5 = N3.frac (14104152586111305633886893765350085255338478758024646445261530091649908665172179102566632420877443369140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_87a86e1ce3c8d08a
  have hBridge3 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (41203556105 : Int) * (41203556105 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1697733035697882771025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P04AtanDown ^ 2) = (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanDown) := pow_two q11EdgeS001G030082P04AtanDown
  have hBridge10 : (q11EdgeS001G030082P04AtanDown ^ 2) = N3.frac (1697733035697882771025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14104152586111305633886893765350085255338478758024646445261530091649908665172179102566632420877443369140625 : Int) * (1697733035697882771025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (23945085785964890851386172903828057640446859121359825844274159567705660196787622898802544410462458417716292863420246347900390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P04AtanP5 * (q11EdgeS001G030082P04AtanDown ^ 2)) = N3.frac (23945085785964890851386172903828057640446859121359825844274159567705660196787622898802544410462458417716292863420246347900390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23945085785964890851386172903828057640446859121359825844274159567705660196787622898802544410462458417716292863420246347900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (23945085785964890851386172903828057640446859121359825844274159567705660196787622898802544410462458417716292863420246347900390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P04AtanP5 * (q11EdgeS001G030082P04AtanDown ^ 2)) = q11EdgeS001G030082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P04AtanDown ^ 2) 5 q11EdgeS001G030082P04AtanP5 q11EdgeS001G030082P04AtanP6 q11EdgeS001G030082P04AtanP5_exact hBridge19
def q11EdgeS001G030082P04AtanSeries : QI := ⟨((282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795 : Rat) / (9009 * 2 ^ 507)), ((282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G030082P04AtanShifted : QI := ⟨((282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795 : Rat) / (9009 * 2 ^ 507)), ((282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G030082P04AtanPositive : QI := ⟨((538533097603707498302453200908410799606229450102039360323399352954701920837462884364607592087436752498902103737949407234726631793500591350470612113268812876103605218069971 : Rat) / (859165191650390625 * 2 ^ 507)), ((538533097604035033218668817436097099657208312068162412386247554507921599722435662720171304593777027180721517443125308102809934813799611093353666811120556265791253942743597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G030082P04AtanValue : QI := ⟨((1644855498561 : Rat) / 1099511627776), ((1644855498563 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7a5ffbc4e46b28cc : q11EdgeS001G030082P04AtanSeries.lo = N3.frac (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_face857874603bfa : q11EdgeS001G030082P04AtanSeries.hi = N3.frac (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P04AtanSeries_exact : atser q11EdgeS001G030082P04AtanRatio = q11EdgeS001G030082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082P04AtanRatio q11EdgeS001G030082P04AtanDown q11EdgeS001G030082P04AtanUp q11EdgeS001G030082P04AtanH0 q11EdgeS001G030082P04AtanP6 q11EdgeS001G030082P04AtanSeries
    q11EdgeS001G030082P04AtanDown_exact q11EdgeS001G030082P04AtanUp_exact q11EdgeS001G030082P04AtanH0_exact q11EdgeS001G030082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P04AtanDown = N3.frac (41203556105) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G030082P04AtanUp = N3.frac (82407112211) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082P04AtanH0 = N3.frac (1744296561976292216855226955522779375923858384310258572578046429825319793448773379600710997798650192439115945972745477457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_f939ea3ba15b35bc
  have hBridge7 : q11EdgeS001G030082P04AtanP6 = N3.frac (23945085785964890851386172903828057640446859121359825844274159567705660196787622898802544410462458417716292863420246347900390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_66b2bda7f972cae6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (41203556105 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 41203556105 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (41203556105 : Int) * (1744296561976292216855226955522779375923858384310258572578046429825319793448773379600710997798650192439115945972745477457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (71871221255148766037069170524391179621415585146002390822276750562602509458933545389808358095687214697434160676488167081284512224985 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanH0) = N3.frac (71871221255148766037069170524391179621415585146002390822276750562602509458933545389808358095687214697434160676488167081284512224985) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (41203556105 : Int) * (23945085785964890851386172903828057640446859121359825844274159567705660196787622898802544410462458417716292863420246347900390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (986622685621042401755291392264110142261326077077980588067579326749682716044404160880393375933244054410602798970547222588635094068603515625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanP6) = N3.frac (986622685621042401755291392264110142261326077077980588067579326749682716044404160880393375933244054410602798970547222588635094068603515625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (986622685621042401755291392264110142261326077077980588067579326749682716044404160880393375933244054410602798970547222588635094068603515625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (986622685621042401755291392264110142261326077077980588067579326749682716044404160880393375933244054410602798970547222588635094068603515625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanP6) / (13 : Rat)) = N3.frac (986622685621042401755291392264110142261326077077980588067579326749682716044404160880393375933244054410602798970547222588635094068603515625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((71871221255148766037069170524391179621415585146002390822276750562602509458933545389808358095687214697434160676488167081284512224985 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (986622685621042401755291392264110142261326077077980588067579326749682716044404160880393375933244054410602798970547222588635094068603515625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanH0) - ((q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanP6) / (13 : Rat))) = N3.frac (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((71871221255148766037069170524391179621415585146002390822276750562602509458933545389808358095687214697434160676488167081284512224985 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (986622685621042401755291392264110142261326077077980588067579326749682716044404160880393375933244054410602798970547222588635094068603515625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (282382668953402191628007085010964573054683096697756373801880574595694320871314705441898065696052958036849615554813179725512046670869835009236903898724602045 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanH0) + ((q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanP6) / (13 : Rat))) = N3.frac (282382668953402191628007085010964573054683096697756373801880574595694320871314705441898065696052958036849615554813179725512046670869835009236903898724602045) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((82407112211 : Int) * 549755813888 - (41203556105 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G030082P04AtanUp - q11EdgeS001G030082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((282382668953402191628007085010964573054683096697756373801880574595694320871314705441898065696052958036849615554813179725512046670869835009236903898724602045 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanH0) + ((q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P04AtanUp - q11EdgeS001G030082P04AtanDown)) = N3.frac (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082P04AtanSeries.lo = N3.frac (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a5ffbc4e46b28cc
  have hBridge52 : q11EdgeS001G030082P04AtanSeries.hi = N3.frac (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_face857874603bfa
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanH0) - ((q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanP6) / (13 : Rat))) = q11EdgeS001G030082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanH0) + ((q11EdgeS001G030082P04AtanDown * q11EdgeS001G030082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P04AtanUp - q11EdgeS001G030082P04AtanDown)) = q11EdgeS001G030082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_471671cc12443a1e : q11EdgeS001G030082P04AtanShifted.lo = N3.frac (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe1e4cb73ebe4042 : q11EdgeS001G030082P04AtanShifted.hi = N3.frac (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P04AtanShifted_exact : atanS q11EdgeS001G030082P04AtanReduced = q11EdgeS001G030082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082P04AtanReduced q11EdgeS001G030082P04AtanRatio q11EdgeS001G030082P04AtanIndex q11EdgeS001G030082P04AtanSeries q11EdgeS001G030082P04AtanShifted
    q11EdgeS001G030082P04AtanIndex_exact q11EdgeS001G030082P04AtanRatio_exact q11EdgeS001G030082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P04AtanSeries.lo = N3.frac (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7a5ffbc4e46b28cc
  have hBridge5 : q11EdgeS001G030082P04AtanSeries.hi = N3.frac (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_face857874603bfa
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082P04AtanSeries.lo) = N3.frac (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082P04AtanSeries.hi) = N3.frac (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082P04AtanShifted.lo = N3.frac (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_471671cc12443a1e
  have hBridge17 : q11EdgeS001G030082P04AtanShifted.hi = N3.frac (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe1e4cb73ebe4042
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082P04AtanSeries.lo) = q11EdgeS001G030082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082P04AtanSeries.hi) = q11EdgeS001G030082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_4b814d76c91a7f9e : q11EdgeS001G030082P04AtanPositive.lo = N3.frac (538533097603707498302453200908410799606229450102039360323399352954701920837462884364607592087436752498902103737949407234726631793500591350470612113268812876103605218069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d818dc302dfcc0c8 : q11EdgeS001G030082P04AtanPositive.hi = N3.frac (538533097604035033218668817436097099657208312068162412386247554507921599722435662720171304593777027180721517443125308102809934813799611093353666811120556265791253942743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G030082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P04AtanPositive_exact : atanP q11EdgeS001G030082P04AtanMagnitude = q11EdgeS001G030082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082P04AtanMagnitude q11EdgeS001G030082P04AtanReduced q11EdgeS001G030082P04AtanShifted q11EdgeS001G030082P04AtanPositive
    q11EdgeS001G030082P04AtanReduced_exact q11EdgeS001G030082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P04AtanMagnitude = N3.frac (330752558605555335811) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (1 : Int) * 24789517930000000000 < (330752558605555335811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 305963040675555335810 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082P04AtanShifted.lo = N3.frac (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_471671cc12443a1e
  have hBridge24 : q11EdgeS001G030082P04AtanShifted.hi = N3.frac (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fe1e4cb73ebe4042
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (282382668956835276673148292776164378894918281664612955914584276389894778030648808712775417804410360097701544164210015763411552562674655665107839953695838397 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (538533097603707498302453200908410799606229450102039360323399352954701920837462884364607592087436752498902103737949407234726631793500591350470612113268812876103605218069971 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P04AtanShifted.hi) = N3.frac (538533097603707498302453200908410799606229450102039360323399352954701920837462884364607592087436752498902103737949407234726631793500591350470612113268812876103605218069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (282382668953400824168964814246195740220813418641099199603937744514599259206367830381653628151885977811630572078553766630032673492419327160996524814251945795 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (538533097604035033218668817436097099657208312068162412386247554507921599722435662720171304593777027180721517443125308102809934813799611093353666811120556265791253942743597 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P04AtanShifted.lo) = N3.frac (538533097604035033218668817436097099657208312068162412386247554507921599722435662720171304593777027180721517443125308102809934813799611093353666811120556265791253942743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082P04AtanPositive.lo = N3.frac (538533097603707498302453200908410799606229450102039360323399352954701920837462884364607592087436752498902103737949407234726631793500591350470612113268812876103605218069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b814d76c91a7f9e
  have hBridge46 : q11EdgeS001G030082P04AtanPositive.hi = N3.frac (538533097604035033218668817436097099657208312068162412386247554507921599722435662720171304593777027180721517443125308102809934813799611093353666811120556265791253942743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d818dc302dfcc0c8
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (538533097603707498302453200908410799606229450102039360323399352954701920837462884364607592087436752498902103737949407234726631793500591350470612113268812876103605218069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (538533097603707498302453200908410799606229450102039360323399352954701920837462884364607592087436752498902103737949407234726631793500591350470612113268812876103605218069971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P04AtanShifted.hi) = q11EdgeS001G030082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (538533097604035033218668817436097099657208312068162412386247554507921599722435662720171304593777027180721517443125308102809934813799611093353666811120556265791253942743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (538533097604035033218668817436097099657208312068162412386247554507921599722435662720171304593777027180721517443125308102809934813799611093353666811120556265791253942743597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P04AtanShifted.lo) = q11EdgeS001G030082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082P04AtanValue_exact : atanI q11EdgeS001G030082P04AtanArgument = q11EdgeS001G030082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082P04AtanArgument q11EdgeS001G030082P04AtanMagnitude q11EdgeS001G030082P04AtanPositive q11EdgeS001G030082P04AtanValue
    q11EdgeS001G030082P04AtanMagnitude_exact q11EdgeS001G030082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P04AtanArgument = N3.frac (330752558605555335811) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (0 : Int) * 24789517930000000000 ≤ (330752558605555335811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330752558605555335811 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P04AtanPositive.lo = N3.frac (538533097603707498302453200908410799606229450102039360323399352954701920837462884364607592087436752498902103737949407234726631793500591350470612113268812876103605218069971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4b814d76c91a7f9e
  have hBridge10 : q11EdgeS001G030082P04AtanPositive.hi = N3.frac (538533097604035033218668817436097099657208312068162412386247554507921599722435662720171304593777027180721517443125308102809934813799611093353666811120556265791253942743597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d818dc302dfcc0c8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1644855498561 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (538533097603707498302453200908410799606229450102039360323399352954701920837462884364607592087436752498902103737949407234726631793500591350470612113268812876103605218069971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 104590016671427050805179861023419187989382329514047050631291920901155615331439684294584164687602272286982435025130365044625180159875836994146568160635985742201263275114496 rfl
  have hInt13 : (538533097603707498302453200908410799606229450102039360323399352954701920837462884364607592087436752498902103737949407234726631793500591350470612113268812876103605218069971 : Int) * 1099511627776 < ((1644855498561 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 255395041757971656555035299849625743191278415026992630624261935729436051804909352142712957648384917065707239502520863955887982245176427483605344742839214257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G030082P04AtanPositive.lo) = N3.frac (1644855498561) 1099511627776 := root129_rdn_cert (1644855498561 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1644855498563 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (538533097604035033218668817436097099657208312068162412386247554507921599722435662720171304593777027180721517443125308102809934813799611093353666811120556265791253942743597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 104733407123736649592737440296894559348694326512428113950438688803000143370208691781171178305839119190210880370963085059744385509332034558608879972075327210190240871350271 rfl
  have hInt17 : (538533097604035033218668817436097099657208312068162412386247554507921599722435662720171304593777027180721517443125308102809934813799611093353666811120556265791253942743597 : Int) * 1099511627776 ≤ (1644855498563 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 255251651305662057767477720576150371831966418028611567305115167827591523766140344656125944030148070162478794156688143940768776895720229919143032931399872789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G030082P04AtanPositive.hi) = N3.frac (1644855498563) 1099511627776 := root129_rup_cert (1644855498563 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082P04AtanValue.lo = N3.frac (1644855498561) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G030082P04AtanValue.hi = N3.frac (1644855498563) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1644855498561 : Int) * 1099511627776 = (1644855498561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082P04AtanPositive.lo) = q11EdgeS001G030082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1644855498563 : Int) * 1099511627776 = (1644855498563 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082P04AtanPositive.hi) = q11EdgeS001G030082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082P04 : EV := ⟨⟨((-697919913049 : Rat) / 1099511627776), ((-87239988959 : Rat) / 137438953472)⟩, ⟨((276487965949 : Rat) / 549755813888), ((138243983183 : Rat) / 274877906944)⟩, ⟨((1644855498561 : Rat) / 1099511627776), ((1644855498563 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G030082P04AtU_exact : edge q11EdgeS001G030082P04U q11EdgeS001G030082Y = q11EdgeS001G030082P04 := by
  refine q11Edge082_exact q11EdgeS001G030082P04U q11EdgeS001G030082Y q11EdgeS001G030082P04LogArgument q11EdgeS001G030082P04AtanArgument q11EdgeS001G030082P04LogValue q11EdgeS001G030082P04AtanValue q11EdgeS001G030082P04
    q11EdgeS001G030082P04LogArgument_exact q11EdgeS001G030082P04AtanArgument_exact q11EdgeS001G030082P04LogValue_exact q11EdgeS001G030082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P04U = N3.frac (330752558605555335811) (200585915790318445000) := rfl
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
  have hInt18 : (0 : Int) * 200585915790318445000 ≤ (330752558605555335811 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 330752558605555335811 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082P04LogValue.lo = N3.frac (276487965949) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G030082P04LogValue.hi = N3.frac (138243983183) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (276487965949 : Int) * (549755813888 : Int) = (276487965949 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P04LogValue.lo) = N3.frac (276487965949) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (138243983183 : Int) * (274877906944 : Int) = (138243983183 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P04LogValue.hi) = N3.frac (138243983183) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082P04AtanValue.lo = N3.frac (1644855498561) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G030082P04AtanValue.hi = N3.frac (1644855498563) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((276487965949 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-273267847939 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P04LogValue.lo) - (1 : Rat)) = N3.frac (-273267847939) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (330752558605555335811 : Int) * (-273267847939 : Int) * (110273273389776347481673564160000 : Int) = (-90384039890458081387050429243529 : Int) * 200585915790318445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P04LogValue.lo) - (1 : Rat))) = N3.frac (-90384039890458081387050429243529) (110273273389776347481673564160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (1644855498561 : Int) * (344603979343051085880229888 : Int) = (63711210740370310466765625 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082P04AtanValue.lo) = N3.frac (63711210740370310466765625) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-90384039890458081387050429243529 : Int) * 344603979343051085880229888 + (63711210740370310466765625 : Int) * 110273273389776347481673564160000) * (110273273389776347481673564160000 : Int) = (-69996452453539582037685429243529 : Int) * 110273273389776347481673564160000 * 344603979343051085880229888 := rfl
  have hBridge57 : ((q11EdgeS001G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P04AtanValue.lo)) = N3.frac (-69996452453539582037685429243529) (110273273389776347481673564160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((138243983183 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-136633923761 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P04LogValue.hi) - (1 : Rat)) = N3.frac (-136633923761) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55136636694888173740836782080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (330752558605555335811 : Int) * (-136633923761 : Int) * (55136636694888173740836782080000 : Int) = (-45192019876267132224266927105171 : Int) * 200585915790318445000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P04LogValue.hi) - (1 : Rat))) = N3.frac (-45192019876267132224266927105171) (55136636694888173740836782080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (1644855498563 : Int) * (344603979343051085880229888 : Int) = (63711210740447777710296875 : Int) * 40117183158063689 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082P04AtanValue.hi) = N3.frac (63711210740447777710296875) (344603979343051085880229888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55136636694888173740836782080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (344603979343051085880229888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55136636694888173740836782080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-45192019876267132224266927105171 : Int) * 344603979343051085880229888 + (63711210740447777710296875 : Int) * 55136636694888173740836782080000) * (55136636694888173740836782080000 : Int) = (-34998226157795487790619427105171 : Int) * 55136636694888173740836782080000 * 344603979343051085880229888 := rfl
  have hBridge77 : ((q11EdgeS001G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P04AtanValue.hi)) = N3.frac (-34998226157795487790619427105171) (55136636694888173740836782080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110273273389776347481673564160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-697919913049 : Int) * 110273273389776347481673564160000 ≤ (-69996452453539582037685429243529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84619060864226736559279619178496 rfl
  have hInt80 : (-69996452453539582037685429243529 : Int) * 1099511627776 < ((-697919913049 : Int)+1) * 110273273389776347481673564160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25654212525549610922393944981503 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P04AtanValue.lo))) = N3.frac (-697919913049) 1099511627776 := root129_rdn_cert (-697919913049 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55136636694888173740836782080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-697919911672 : Int)-1) * 55136636694888173740836782080000 < (-34998226157795487790619427105171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12345855445184782648007463010303 rfl
  have hInt84 : (-34998226157795487790619427105171 : Int) * 1099511627776 ≤ (-697919911672 : Int) * 55136636694888173740836782080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42790781249703391092829319069696 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P04AtanValue.hi))) = N3.frac (-697919911672) 1099511627776 := root129_rup_cert (-697919911672 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082P04.g.lo = N3.frac (-697919913049) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-697919913049 : Int) * 1099511627776 = (-697919913049 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P04AtanValue.lo))) = q11EdgeS001G030082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082P04.g.hi = N3.frac (-87239988959) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-697919911672 : Int) * 137438953472 = (-87239988959 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P04AtanValue.hi))) = q11EdgeS001G030082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082P04.l.lo = N3.frac (276487965949) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (276487965949 : Int) * 549755813888 = (276487965949 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P04LogValue.lo) = q11EdgeS001G030082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082P04.l.hi = N3.frac (138243983183) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (138243983183 : Int) * 274877906944 = (138243983183 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P04LogValue.hi) = q11EdgeS001G030082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082P04.a.lo = N3.frac (1644855498561) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1644855498561 : Int) * 1099511627776 = (1644855498561 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G030082P04AtanValue.lo = q11EdgeS001G030082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082P04.a.hi = N3.frac (1644855498563) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1644855498563 : Int) * 1099511627776 = (1644855498563 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G030082P04AtanValue.hi = q11EdgeS001G030082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082P04_exact : edge (q11EdgeS001G030082X - pinnedEdge 4) q11EdgeS001G030082Y = q11EdgeS001G030082P04 := by
  rw [q11EdgeS001G030082P04U_exact]
  exact q11EdgeS001G030082P04AtU_exact

end Li2Lean.P0.Q11Data
end
