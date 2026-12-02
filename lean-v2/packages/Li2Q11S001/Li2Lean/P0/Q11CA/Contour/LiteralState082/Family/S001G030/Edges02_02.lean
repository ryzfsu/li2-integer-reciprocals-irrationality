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
def q11EdgeS001G030082P02U : Rat := ((380899037553134947061 : Rat) / 200585915790318445000)
def q11EdgeS001G030082P02LogArgument : Rat := ((145698597008106298124020030174175272537721 : Rat) / 40234709613440722488007594507218025000000)
def q11EdgeS001G030082P02AtanArgument : Rat := ((380899037553134947061 : Rat) / 24789517930000000000)
theorem q11EdgeS001G030082P02U_exact : q11EdgeS001G030082X - pinnedEdge 2 = q11EdgeS001G030082P02U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 32 - (16 : Int) * 200585915790318445000) * (200585915790318445000 : Int) = (380899037553134947061 : Int) * 200585915790318445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G030082X - pinnedEdge 2) = N3.frac (380899037553134947061) (200585915790318445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082P02U = N3.frac (380899037553134947061) (200585915790318445000) := rfl
  have hInt9 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (380899037553134947061 : Int) * 200585915790318445000 = (380899037553134947061 : Int) * 200585915790318445000 := rfl
  have hBridge12 : (q11EdgeS001G030082X - pinnedEdge 2) = q11EdgeS001G030082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082P02LogArgument_exact : q11EdgeS001G030082P02U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082P02LogArgument := by
  have hBridge1 : q11EdgeS001G030082P02U = N3.frac (380899037553134947061) (200585915790318445000) := rfl
  have hInt2 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (380899037553134947061 : Int) * (380899037553134947061 : Int) * (40234709613440722488007594507218025000000 : Int) = (145084076808904506639120030174175272537721 : Int) * 200585915790318445000 * 200585915790318445000 := rfl
  have hBridge6 : (q11EdgeS001G030082P02U * q11EdgeS001G030082P02U) = N3.frac (145084076808904506639120030174175272537721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02U ^ 2) = (q11EdgeS001G030082P02U * q11EdgeS001G030082P02U) := pow_two q11EdgeS001G030082P02U
  have hBridge8 : (q11EdgeS001G030082P02U ^ 2) = N3.frac (145084076808904506639120030174175272537721) (40234709613440722488007594507218025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((145084076808904506639120030174175272537721 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 40234709613440722488007594507218025000000) * (40234709613440722488007594507218025000000 : Int) = (145698597008106298124020030174175272537721 : Int) * 40234709613440722488007594507218025000000 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082P02U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (145698597008106298124020030174175272537721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082P02LogArgument = N3.frac (145698597008106298124020030174175272537721) (40234709613440722488007594507218025000000) := rfl
  have hInt23 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145698597008106298124020030174175272537721 : Int) * 40234709613440722488007594507218025000000 = (145698597008106298124020030174175272537721 : Int) * 40234709613440722488007594507218025000000 := rfl
  have hBridge26 : ((q11EdgeS001G030082P02U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082P02AtanArgument_exact : q11EdgeS001G030082P02U / q11EdgeS001G030082Y = q11EdgeS001G030082P02AtanArgument := by
  have hBridge1 : q11EdgeS001G030082P02U = N3.frac (380899037553134947061) (200585915790318445000) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (380899037553134947061 : Int) * 40117183158063689 * (24789517930000000000 : Int) = (380899037553134947061 : Int) * 200585915790318445000 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082P02U / q11EdgeS001G030082Y) = N3.frac (380899037553134947061) (24789517930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082P02AtanArgument = N3.frac (380899037553134947061) (24789517930000000000) := rfl
  have hInt10 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (380899037553134947061 : Int) * 24789517930000000000 = (380899037553134947061 : Int) * 24789517930000000000 := rfl
  have hBridge13 : (q11EdgeS001G030082P02U / q11EdgeS001G030082Y) = q11EdgeS001G030082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082P02LogK : Int := 2
def q11EdgeS001G030082P02LogDown : Rat := ((497696215221 : Rat) / 549755813888)
def q11EdgeS001G030082P02LogUp : Rat := ((995392430443 : Rat) / 1099511627776)
def q11EdgeS001G030082P02LogY : Rat := ((-52059598667 : Rat) / 1047452029109)
theorem q11EdgeS001G030082P02LogK_exact : logRed q11EdgeS001G030082P02LogArgument = q11EdgeS001G030082P02LogK := by
  have hBridge1 : q11EdgeS001G030082P02LogArgument = N3.frac (145698597008106298124020030174175272537721) (40234709613440722488007594507218025000000) := rfl
  have hInt2 : (40234709613440722488007594507218025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3841815000577533808653285510645377027319 : Int) * 145698597008106298124020030174175272537721 + (13912044126245062771152394510832249339131 : Int) * 40234709613440722488007594507218025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082P02LogArgument.num = (145698597008106298124020030174175272537721 : Int) ∧ q11EdgeS001G030082P02LogArgument.den = (40234709613440722488007594507218025000000 : Nat) := N3.canonical hInt2 (-3841815000577533808653285510645377027319) (13912044126245062771152394510832249339131) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 145698597008106298124020030174175272537721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145698597008106298124020030174175272537721 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145698597008106298124020030174175272537721 = 136 := N3.log2 hInt5 hInt6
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
  have hInt21 : (145698597008106298124020030174175272537721 : Int) * 1 * (160938838453762889952030378028872100000000 : Int) = (145698597008106298124020030174175272537721 : Int) * 40234709613440722488007594507218025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082P02LogArgument / pow2z (2 : Int)) = N3.frac (145698597008106298124020030174175272537721) (160938838453762889952030378028872100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (145698597008106298124020030174175272537721 : Int) * 3 ≤ (4 : Int) * 160938838453762889952030378028872100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 206659562790732665436061421592962582386837 rfl
  have hBridge42 : (q11EdgeS001G030082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (160938838453762889952030378028872100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 160938838453762889952030378028872099999999 rfl
  have hInt45 : (2 : Int) * 160938838453762889952030378028872100000000 ≤ (145698597008106298124020030174175272537721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 115218114116793114467999334464781617613163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G030082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G030082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145698597008106298124020030174175272537721 : Int) - (Nat.log2 40234709613440722488007594507218025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G030082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G030082P02LogDown_exact : rdn (q11EdgeS001G030082P02LogArgument / pow2z q11EdgeS001G030082P02LogK) = q11EdgeS001G030082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G030082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P02LogArgument = N3.frac (145698597008106298124020030174175272537721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160938838453762889952030378028872100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145698597008106298124020030174175272537721 : Int) * 1 * (160938838453762889952030378028872100000000 : Int) = (145698597008106298124020030174175272537721 : Int) * 40234709613440722488007594507218025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P02LogArgument / pow2z q11EdgeS001G030082P02LogK) = N3.frac (145698597008106298124020030174175272537721) (160938838453762889952030378028872100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160938838453762889952030378028872100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (995392430442 : Int) * 160938838453762889952030378028872100000000 ≤ (145698597008106298124020030174175272537721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58947047841499722861053839313578871338496 rfl
  have hInt18 : (145698597008106298124020030174175272537721 : Int) * 1099511627776 < ((995392430442 : Int)+1) * 160938838453762889952030378028872100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101991790612263167090976538715293228661503 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082P02LogArgument / pow2z q11EdgeS001G030082P02LogK)) = N3.frac (995392430442) 1099511627776 := root129_rdn_cert (995392430442 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P02LogDown = N3.frac (497696215221) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995392430442 : Int) * 549755813888 = (497696215221 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082P02LogArgument / pow2z q11EdgeS001G030082P02LogK)) = q11EdgeS001G030082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P02LogUp_exact : rup (q11EdgeS001G030082P02LogArgument / pow2z q11EdgeS001G030082P02LogK) = q11EdgeS001G030082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G030082P02LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P02LogArgument = N3.frac (145698597008106298124020030174175272537721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (160938838453762889952030378028872100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145698597008106298124020030174175272537721 : Int) * 1 * (160938838453762889952030378028872100000000 : Int) = (145698597008106298124020030174175272537721 : Int) * 40234709613440722488007594507218025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P02LogArgument / pow2z q11EdgeS001G030082P02LogK) = N3.frac (145698597008106298124020030174175272537721) (160938838453762889952030378028872100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (160938838453762889952030378028872100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((995392430443 : Int)-1) * 160938838453762889952030378028872100000000 < (145698597008106298124020030174175272537721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58947047841499722861053839313578871338495 rfl
  have hInt18 : (145698597008106298124020030174175272537721 : Int) * 1099511627776 ≤ (995392430443 : Int) * 160938838453762889952030378028872100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 101991790612263167090976538715293228661504 rfl
  have hBridge19 : (rup (q11EdgeS001G030082P02LogArgument / pow2z q11EdgeS001G030082P02LogK)) = N3.frac (995392430443) 1099511627776 := root129_rup_cert (995392430443 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P02LogUp = N3.frac (995392430443) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (995392430443 : Int) * 1099511627776 = (995392430443 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082P02LogArgument / pow2z q11EdgeS001G030082P02LogK)) = q11EdgeS001G030082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P02LogY_exact : logCoordinate q11EdgeS001G030082P02LogDown = q11EdgeS001G030082P02LogY := by
  have hBridge1 : q11EdgeS001G030082P02LogDown = N3.frac (497696215221) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((497696215221 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-52059598667 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082P02LogDown - (1 : Rat)) = N3.frac (-52059598667) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((497696215221 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1047452029109 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082P02LogDown + (1 : Rat)) = N3.frac (1047452029109) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-52059598667 : Int) * 549755813888 * (1047452029109 : Int) = (-52059598667 : Int) * 549755813888 * (1047452029109 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082P02LogDown - (1 : Rat)) / (q11EdgeS001G030082P02LogDown + (1 : Rat))) = N3.frac (-52059598667) (1047452029109) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082P02LogDown = ((q11EdgeS001G030082P02LogDown - (1 : Rat)) / (q11EdgeS001G030082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082P02LogDown = N3.frac (-52059598667) (1047452029109) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hInt23 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-52059598667 : Int) * 1047452029109 = (-52059598667 : Int) * 1047452029109 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082P02LogDown = q11EdgeS001G030082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082P02LogH0 : Rat := ((5513186010356485458333919915481337375957219179025033185793970152245317962587240555331093148493899145574954575678511431188108 : Rat) / 5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465)
def q11EdgeS001G030082P02LogH1 : Rat := ((1676098207149173505090133556354814671104797505261513145661797159407690182398534661083400042738678787 : Rat) / 5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265)
def q11EdgeS001G030082P02LogH2 : Rat := ((916864526493107930035717474188931247229183585503840209218939377223862984288 : Rat) / 4576232629423541051486923726011346575308541044799481180167433471742266654065)
def q11EdgeS001G030082P02LogH3 : Rat := ((119400747237221391208120598368696016461250199416255 : Rat) / 834199267647031435398794320882036831371001507857573)
def q11EdgeS001G030082P02LogH4 : Rat := ((12093105102450497190264692 : Rat) / 108618419575171576950054219)
def q11EdgeS001G030082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P02LogP1 : Rat := ((2710201813369108176889 : Rat) / 1097155753284561383333881)
def q11EdgeS001G030082P02LogP2 : Rat := ((7345193869189202269531625845760321313718321 : Rat) / 1203750746965413326693786898819677967346322522161)
def q11EdgeS001G030082P02LogP3 : Rat := ((19906957743824231948861013426328360795758600255677391889988083369 : Rat) / 1320702057553691501150627337954212575846620792149922418518739818684636841)
def q11EdgeS001G030082P02LogP4 : Rat := ((53951872975974643861364964826557221507824093689677409267472811487306843501266931059041 : Rat) / 1449015860819790541343998277396392256876600575199101877508492193840231864058421142729956336109921)
def q11EdgeS001G030082P02LogP5 : Rat := ((146220463974146262709009556021176089708935598524035864852953373474351836160895909922444802726279673530703449 : Rat) / 1589796088299014446518166036909080940376826640845485308477011724097166019393904027291708487777167945614385511237459533401)
def q11EdgeS001G030082P02LogP6 : Rat := ((396286966614403555202492820821671868259263520570185258425416128516978467113579392822392507925560880463990945831609096826094390161 : Rat) / 1744253924826554258332677062599560596181494249109100173796723925700185989370048516985587016060304375828906611248851812798172981061597480054459281)
theorem q11EdgeS001G030082P02LogH6_exact : hsum (q11EdgeS001G030082P02LogY ^ 2) 6 0 = q11EdgeS001G030082P02LogH6 := by
  have hBridge1 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hInt2 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52059598667 : Int) * (-52059598667 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1047452029109 * 1047452029109 := rfl
  have hBridge6 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02LogY ^ 2) = (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) := pow_two q11EdgeS001G030082P02LogY
  have hBridge8 : (q11EdgeS001G030082P02LogY ^ 2) = N3.frac (2710201813369108176889) (1097155753284561383333881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082P02LogH5_exact : hsum (q11EdgeS001G030082P02LogY ^ 2) 5 1 = q11EdgeS001G030082P02LogH5 := by
  have hBridge1 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hInt2 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52059598667 : Int) * (-52059598667 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1047452029109 * 1047452029109 := rfl
  have hBridge6 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02LogY ^ 2) = (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) := pow_two q11EdgeS001G030082P02LogY
  have hBridge8 : (q11EdgeS001G030082P02LogY ^ 2) = N3.frac (2710201813369108176889) (1097155753284561383333881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2710201813369108176889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1097155753284561383333881 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH6)) = q11EdgeS001G030082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P02LogY ^ 2) 5 0 q11EdgeS001G030082P02LogH6 q11EdgeS001G030082P02LogH5 q11EdgeS001G030082P02LogH6_exact hBridge32
theorem q11EdgeS001G030082P02LogH4_exact : hsum (q11EdgeS001G030082P02LogY ^ 2) 4 2 = q11EdgeS001G030082P02LogH4 := by
  have hBridge1 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hInt2 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52059598667 : Int) * (-52059598667 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1047452029109 * 1047452029109 := rfl
  have hBridge6 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02LogY ^ 2) = (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) := pow_two q11EdgeS001G030082P02LogY
  have hBridge8 : (q11EdgeS001G030082P02LogY ^ 2) = N3.frac (2710201813369108176889) (1097155753284561383333881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P02LogH4 = N3.frac (12093105102450497190264692) (108618419575171576950054219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12068713286130175216672691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2710201813369108176889 : Int) * (1 : Int) * (12068713286130175216672691 : Int) = (2710201813369108176889 : Int) * 1097155753284561383333881 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH5) = N3.frac (2710201813369108176889) (12068713286130175216672691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12068713286130175216672691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (108618419575171576950054219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12068713286130175216672691 + (2710201813369108176889 : Int) * 9) * (108618419575171576950054219 : Int) = (12093105102450497190264692 : Int) * 9 * 12068713286130175216672691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH5)) = N3.frac (12093105102450497190264692) (108618419575171576950054219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (108618419575171576950054219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (108618419575171576950054219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12093105102450497190264692 : Int) * 108618419575171576950054219 = (12093105102450497190264692 : Int) * 108618419575171576950054219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH5)) = q11EdgeS001G030082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P02LogY ^ 2) 4 1 q11EdgeS001G030082P02LogH5 q11EdgeS001G030082P02LogH4 q11EdgeS001G030082P02LogH5_exact hBridge32
theorem q11EdgeS001G030082P02LogH3_exact : hsum (q11EdgeS001G030082P02LogY ^ 2) 3 3 = q11EdgeS001G030082P02LogH3 := by
  have hBridge1 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hInt2 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52059598667 : Int) * (-52059598667 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1047452029109 * 1047452029109 := rfl
  have hBridge6 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02LogY ^ 2) = (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) := pow_two q11EdgeS001G030082P02LogY
  have hBridge8 : (q11EdgeS001G030082P02LogY ^ 2) = N3.frac (2710201813369108176889) (1097155753284561383333881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P02LogH3 = N3.frac (119400747237221391208120598368696016461250199416255) (834199267647031435398794320882036831371001507857573) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P02LogH4 = N3.frac (12093105102450497190264692) (108618419575171576950054219) := rfl
  have hInt19 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (108618419575171576950054219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119171323949575919342684902983148118767285929693939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2710201813369108176889 : Int) * (12093105102450497190264692 : Int) * (119171323949575919342684902983148118767285929693939 : Int) = (32774755377924552205099340792556813423467103188 : Int) * 1097155753284561383333881 * 108618419575171576950054219 := rfl
  have hBridge23 : ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH4) = N3.frac (32774755377924552205099340792556813423467103188) (119171323949575919342684902983148118767285929693939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119171323949575919342684902983148118767285929693939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (834199267647031435398794320882036831371001507857573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119171323949575919342684902983148118767285929693939 + (32774755377924552205099340792556813423467103188 : Int) * 7) * (834199267647031435398794320882036831371001507857573 : Int) = (119400747237221391208120598368696016461250199416255 : Int) * 7 * 119171323949575919342684902983148118767285929693939 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH4)) = N3.frac (119400747237221391208120598368696016461250199416255) (834199267647031435398794320882036831371001507857573) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (834199267647031435398794320882036831371001507857573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (834199267647031435398794320882036831371001507857573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119400747237221391208120598368696016461250199416255 : Int) * 834199267647031435398794320882036831371001507857573 = (119400747237221391208120598368696016461250199416255 : Int) * 834199267647031435398794320882036831371001507857573 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH4)) = q11EdgeS001G030082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P02LogY ^ 2) 3 2 q11EdgeS001G030082P02LogH4 q11EdgeS001G030082P02LogH3 q11EdgeS001G030082P02LogH4_exact hBridge32
theorem q11EdgeS001G030082P02LogH2_exact : hsum (q11EdgeS001G030082P02LogY ^ 2) 2 4 = q11EdgeS001G030082P02LogH2 := by
  have hBridge1 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hInt2 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52059598667 : Int) * (-52059598667 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1047452029109 * 1047452029109 := rfl
  have hBridge6 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02LogY ^ 2) = (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) := pow_two q11EdgeS001G030082P02LogY
  have hBridge8 : (q11EdgeS001G030082P02LogY ^ 2) = N3.frac (2710201813369108176889) (1097155753284561383333881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P02LogH2 = N3.frac (916864526493107930035717474188931247229183585503840209218939377223862984288) (4576232629423541051486923726011346575308541044799481180167433471742266654065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P02LogH3 = N3.frac (119400747237221391208120598368696016461250199416255) (834199267647031435398794320882036831371001507857573) := rfl
  have hInt19 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (834199267647031435398794320882036831371001507857573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (915246525884708210297384745202269315061708208959896236033486694348453330813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2710201813369108176889 : Int) * (119400747237221391208120598368696016461250199416255 : Int) * (915246525884708210297384745202269315061708208959896236033486694348453330813 : Int) = (323600121679943947666545797332386433495075308788794637090536575081930695 : Int) * 1097155753284561383333881 * 834199267647031435398794320882036831371001507857573 := rfl
  have hBridge23 : ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH3) = N3.frac (323600121679943947666545797332386433495075308788794637090536575081930695) (915246525884708210297384745202269315061708208959896236033486694348453330813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (915246525884708210297384745202269315061708208959896236033486694348453330813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4576232629423541051486923726011346575308541044799481180167433471742266654065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 915246525884708210297384745202269315061708208959896236033486694348453330813 + (323600121679943947666545797332386433495075308788794637090536575081930695 : Int) * 5) * (4576232629423541051486923726011346575308541044799481180167433471742266654065 : Int) = (916864526493107930035717474188931247229183585503840209218939377223862984288 : Int) * 5 * 915246525884708210297384745202269315061708208959896236033486694348453330813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH3)) = N3.frac (916864526493107930035717474188931247229183585503840209218939377223862984288) (4576232629423541051486923726011346575308541044799481180167433471742266654065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4576232629423541051486923726011346575308541044799481180167433471742266654065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4576232629423541051486923726011346575308541044799481180167433471742266654065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (916864526493107930035717474188931247229183585503840209218939377223862984288 : Int) * 4576232629423541051486923726011346575308541044799481180167433471742266654065 = (916864526493107930035717474188931247229183585503840209218939377223862984288 : Int) * 4576232629423541051486923726011346575308541044799481180167433471742266654065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH3)) = q11EdgeS001G030082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P02LogY ^ 2) 2 3 q11EdgeS001G030082P02LogH3 q11EdgeS001G030082P02LogH2 q11EdgeS001G030082P02LogH3_exact hBridge32
theorem q11EdgeS001G030082P02LogH1_exact : hsum (q11EdgeS001G030082P02LogY ^ 2) 1 5 = q11EdgeS001G030082P02LogH1 := by
  have hBridge1 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hInt2 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52059598667 : Int) * (-52059598667 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1047452029109 * 1047452029109 := rfl
  have hBridge6 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02LogY ^ 2) = (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) := pow_two q11EdgeS001G030082P02LogY
  have hBridge8 : (q11EdgeS001G030082P02LogY ^ 2) = N3.frac (2710201813369108176889) (1097155753284561383333881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P02LogH1 = N3.frac (1676098207149173505090133556354814671104797505261513145661797159407690182398534661083400042738678787) (5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P02LogH2 = N3.frac (916864526493107930035717474188931247229183585503840209218939377223862984288) (4576232629423541051486923726011346575308541044799481180167433471742266654065) := rfl
  have hInt19 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4576232629423541051486923726011346575308541044799481180167433471742266654065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2710201813369108176889 : Int) * (916864526493107930035717474188931247229183585503840209218939377223862984288 : Int) * (5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265 : Int) = (2484887902315429837815545961981614412323840906550477139488675522222379411058241230300474531720032 : Int) * 1097155753284561383333881 * 4576232629423541051486923726011346575308541044799481180167433471742266654065 := rfl
  have hBridge23 : ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH2) = N3.frac (2484887902315429837815545961981614412323840906550477139488675522222379411058241230300474531720032) (5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265 + (2484887902315429837815545961981614412323840906550477139488675522222379411058241230300474531720032 : Int) * 3) * (5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265 : Int) = (1676098207149173505090133556354814671104797505261513145661797159407690182398534661083400042738678787 : Int) * 3 * 5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH2)) = N3.frac (1676098207149173505090133556354814671104797505261513145661797159407690182398534661083400042738678787) (5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1676098207149173505090133556354814671104797505261513145661797159407690182398534661083400042738678787 : Int) * 5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265 = (1676098207149173505090133556354814671104797505261513145661797159407690182398534661083400042738678787 : Int) * 5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH2)) = q11EdgeS001G030082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P02LogY ^ 2) 1 4 q11EdgeS001G030082P02LogH2 q11EdgeS001G030082P02LogH1 q11EdgeS001G030082P02LogH2_exact hBridge32
theorem q11EdgeS001G030082P02LogH0_exact : hsum (q11EdgeS001G030082P02LogY ^ 2) 0 6 = q11EdgeS001G030082P02LogH0 := by
  have hBridge1 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hInt2 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52059598667 : Int) * (-52059598667 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1047452029109 * 1047452029109 := rfl
  have hBridge6 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02LogY ^ 2) = (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) := pow_two q11EdgeS001G030082P02LogY
  have hBridge8 : (q11EdgeS001G030082P02LogY ^ 2) = N3.frac (2710201813369108176889) (1097155753284561383333881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P02LogH0 = N3.frac (5513186010356485458333919915481337375957219179025033185793970152245317962587240555331093148493899145574954575678511431188108) (5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P02LogH1 = N3.frac (1676098207149173505090133556354814671104797505261513145661797159407690182398534661083400042738678787) (5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265) := rfl
  have hInt19 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2710201813369108176889 : Int) * (1676098207149173505090133556354814671104797505261513145661797159407690182398534661083400042738678787 : Int) * (5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465 : Int) = (4542564400400401148474597591371917551514868495426591921124528248637705387363100765323238346012214021108779240714147953643 : Int) * 1097155753284561383333881 * 5020839957740574225756954031178499170077420993064888005566925451656403408962429259559298704620876265 := rfl
  have hBridge23 : ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH1) = N3.frac (4542564400400401148474597591371917551514868495426591921124528248637705387363100765323238346012214021108779240714147953643) (5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465 + (4542564400400401148474597591371917551514868495426591921124528248637705387363100765323238346012214021108779240714147953643 : Int) * 1) * (5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465 : Int) = (5513186010356485458333919915481337375957219179025033185793970152245317962587240555331093148493899145574954575678511431188108 : Int) * 1 * 5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH1)) = N3.frac (5513186010356485458333919915481337375957219179025033185793970152245317962587240555331093148493899145574954575678511431188108) (5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5513186010356485458333919915481337375957219179025033185793970152245317962587240555331093148493899145574954575678511431188108 : Int) * 5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465 = (5513186010356485458333919915481337375957219179025033185793970152245317962587240555331093148493899145574954575678511431188108 : Int) * 5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P02LogY ^ 2) * q11EdgeS001G030082P02LogH1)) = q11EdgeS001G030082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P02LogY ^ 2) 0 5 q11EdgeS001G030082P02LogH1 q11EdgeS001G030082P02LogH0 q11EdgeS001G030082P02LogH1_exact hBridge32
theorem q11EdgeS001G030082P02LogP0_exact : (q11EdgeS001G030082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P02LogP0 := by
  have hBridge1 : q11EdgeS001G030082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082P02LogP1_exact : (q11EdgeS001G030082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P02LogP1 := by
  have hBridge1 : q11EdgeS001G030082P02LogP1 = N3.frac (2710201813369108176889) (1097155753284561383333881) := rfl
  have hBridge2 : q11EdgeS001G030082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hInt4 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52059598667 : Int) * (-52059598667 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1047452029109 * 1047452029109 := rfl
  have hBridge8 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P02LogY ^ 2) = (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) := pow_two q11EdgeS001G030082P02LogY
  have hBridge10 : (q11EdgeS001G030082P02LogY ^ 2) = N3.frac (2710201813369108176889) (1097155753284561383333881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2710201813369108176889 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1 * 1097155753284561383333881 := rfl
  have hBridge15 : (q11EdgeS001G030082P02LogP0 * (q11EdgeS001G030082P02LogY ^ 2)) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2710201813369108176889 : Int) * 1097155753284561383333881 = (2710201813369108176889 : Int) * 1097155753284561383333881 := rfl
  have hBridge19 : (q11EdgeS001G030082P02LogP0 * (q11EdgeS001G030082P02LogY ^ 2)) = q11EdgeS001G030082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P02LogY ^ 2) 0 q11EdgeS001G030082P02LogP0 q11EdgeS001G030082P02LogP1 q11EdgeS001G030082P02LogP0_exact hBridge19
theorem q11EdgeS001G030082P02LogP2_exact : (q11EdgeS001G030082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P02LogP2 := by
  have hBridge1 : q11EdgeS001G030082P02LogP2 = N3.frac (7345193869189202269531625845760321313718321) (1203750746965413326693786898819677967346322522161) := rfl
  have hBridge2 : q11EdgeS001G030082P02LogP1 = N3.frac (2710201813369108176889) (1097155753284561383333881) := rfl
  have hBridge3 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hInt4 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52059598667 : Int) * (-52059598667 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1047452029109 * 1047452029109 := rfl
  have hBridge8 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P02LogY ^ 2) = (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) := pow_two q11EdgeS001G030082P02LogY
  have hBridge10 : (q11EdgeS001G030082P02LogY ^ 2) = N3.frac (2710201813369108176889) (1097155753284561383333881) := hBridge9.trans hBridge8
  have hInt11 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1203750746965413326693786898819677967346322522161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2710201813369108176889 : Int) * (2710201813369108176889 : Int) * (1203750746965413326693786898819677967346322522161 : Int) = (7345193869189202269531625845760321313718321 : Int) * 1097155753284561383333881 * 1097155753284561383333881 := rfl
  have hBridge15 : (q11EdgeS001G030082P02LogP1 * (q11EdgeS001G030082P02LogY ^ 2)) = N3.frac (7345193869189202269531625845760321313718321) (1203750746965413326693786898819677967346322522161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1203750746965413326693786898819677967346322522161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1203750746965413326693786898819677967346322522161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7345193869189202269531625845760321313718321 : Int) * 1203750746965413326693786898819677967346322522161 = (7345193869189202269531625845760321313718321 : Int) * 1203750746965413326693786898819677967346322522161 := rfl
  have hBridge19 : (q11EdgeS001G030082P02LogP1 * (q11EdgeS001G030082P02LogY ^ 2)) = q11EdgeS001G030082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P02LogY ^ 2) 1 q11EdgeS001G030082P02LogP1 q11EdgeS001G030082P02LogP2 q11EdgeS001G030082P02LogP1_exact hBridge19
theorem q11EdgeS001G030082P02LogP3_exact : (q11EdgeS001G030082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P02LogP3 := by
  have hBridge1 : q11EdgeS001G030082P02LogP3 = N3.frac (19906957743824231948861013426328360795758600255677391889988083369) (1320702057553691501150627337954212575846620792149922418518739818684636841) := rfl
  have hBridge2 : q11EdgeS001G030082P02LogP2 = N3.frac (7345193869189202269531625845760321313718321) (1203750746965413326693786898819677967346322522161) := rfl
  have hBridge3 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hInt4 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52059598667 : Int) * (-52059598667 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1047452029109 * 1047452029109 := rfl
  have hBridge8 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P02LogY ^ 2) = (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) := pow_two q11EdgeS001G030082P02LogY
  have hBridge10 : (q11EdgeS001G030082P02LogY ^ 2) = N3.frac (2710201813369108176889) (1097155753284561383333881) := hBridge9.trans hBridge8
  have hInt11 : (1203750746965413326693786898819677967346322522161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1320702057553691501150627337954212575846620792149922418518739818684636841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7345193869189202269531625845760321313718321 : Int) * (2710201813369108176889 : Int) * (1320702057553691501150627337954212575846620792149922418518739818684636841 : Int) = (19906957743824231948861013426328360795758600255677391889988083369 : Int) * 1203750746965413326693786898819677967346322522161 * 1097155753284561383333881 := rfl
  have hBridge15 : (q11EdgeS001G030082P02LogP2 * (q11EdgeS001G030082P02LogY ^ 2)) = N3.frac (19906957743824231948861013426328360795758600255677391889988083369) (1320702057553691501150627337954212575846620792149922418518739818684636841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1320702057553691501150627337954212575846620792149922418518739818684636841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1320702057553691501150627337954212575846620792149922418518739818684636841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (19906957743824231948861013426328360795758600255677391889988083369 : Int) * 1320702057553691501150627337954212575846620792149922418518739818684636841 = (19906957743824231948861013426328360795758600255677391889988083369 : Int) * 1320702057553691501150627337954212575846620792149922418518739818684636841 := rfl
  have hBridge19 : (q11EdgeS001G030082P02LogP2 * (q11EdgeS001G030082P02LogY ^ 2)) = q11EdgeS001G030082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P02LogY ^ 2) 2 q11EdgeS001G030082P02LogP2 q11EdgeS001G030082P02LogP3 q11EdgeS001G030082P02LogP2_exact hBridge19
theorem q11EdgeS001G030082P02LogP4_exact : (q11EdgeS001G030082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P02LogP4 := by
  have hBridge1 : q11EdgeS001G030082P02LogP4 = N3.frac (53951872975974643861364964826557221507824093689677409267472811487306843501266931059041) (1449015860819790541343998277396392256876600575199101877508492193840231864058421142729956336109921) := rfl
  have hBridge2 : q11EdgeS001G030082P02LogP3 = N3.frac (19906957743824231948861013426328360795758600255677391889988083369) (1320702057553691501150627337954212575846620792149922418518739818684636841) := rfl
  have hBridge3 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hInt4 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52059598667 : Int) * (-52059598667 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1047452029109 * 1047452029109 := rfl
  have hBridge8 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P02LogY ^ 2) = (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) := pow_two q11EdgeS001G030082P02LogY
  have hBridge10 : (q11EdgeS001G030082P02LogY ^ 2) = N3.frac (2710201813369108176889) (1097155753284561383333881) := hBridge9.trans hBridge8
  have hInt11 : (1320702057553691501150627337954212575846620792149922418518739818684636841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1449015860819790541343998277396392256876600575199101877508492193840231864058421142729956336109921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19906957743824231948861013426328360795758600255677391889988083369 : Int) * (2710201813369108176889 : Int) * (1449015860819790541343998277396392256876600575199101877508492193840231864058421142729956336109921 : Int) = (53951872975974643861364964826557221507824093689677409267472811487306843501266931059041 : Int) * 1320702057553691501150627337954212575846620792149922418518739818684636841 * 1097155753284561383333881 := rfl
  have hBridge15 : (q11EdgeS001G030082P02LogP3 * (q11EdgeS001G030082P02LogY ^ 2)) = N3.frac (53951872975974643861364964826557221507824093689677409267472811487306843501266931059041) (1449015860819790541343998277396392256876600575199101877508492193840231864058421142729956336109921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1449015860819790541343998277396392256876600575199101877508492193840231864058421142729956336109921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1449015860819790541343998277396392256876600575199101877508492193840231864058421142729956336109921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53951872975974643861364964826557221507824093689677409267472811487306843501266931059041 : Int) * 1449015860819790541343998277396392256876600575199101877508492193840231864058421142729956336109921 = (53951872975974643861364964826557221507824093689677409267472811487306843501266931059041 : Int) * 1449015860819790541343998277396392256876600575199101877508492193840231864058421142729956336109921 := rfl
  have hBridge19 : (q11EdgeS001G030082P02LogP3 * (q11EdgeS001G030082P02LogY ^ 2)) = q11EdgeS001G030082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P02LogY ^ 2) 3 q11EdgeS001G030082P02LogP3 q11EdgeS001G030082P02LogP4 q11EdgeS001G030082P02LogP3_exact hBridge19
theorem q11EdgeS001G030082P02LogP5_exact : (q11EdgeS001G030082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P02LogP5 := by
  have hBridge1 : q11EdgeS001G030082P02LogP5 = N3.frac (146220463974146262709009556021176089708935598524035864852953373474351836160895909922444802726279673530703449) (1589796088299014446518166036909080940376826640845485308477011724097166019393904027291708487777167945614385511237459533401) := rfl
  have hBridge2 : q11EdgeS001G030082P02LogP4 = N3.frac (53951872975974643861364964826557221507824093689677409267472811487306843501266931059041) (1449015860819790541343998277396392256876600575199101877508492193840231864058421142729956336109921) := rfl
  have hBridge3 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hInt4 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52059598667 : Int) * (-52059598667 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1047452029109 * 1047452029109 := rfl
  have hBridge8 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P02LogY ^ 2) = (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) := pow_two q11EdgeS001G030082P02LogY
  have hBridge10 : (q11EdgeS001G030082P02LogY ^ 2) = N3.frac (2710201813369108176889) (1097155753284561383333881) := hBridge9.trans hBridge8
  have hInt11 : (1449015860819790541343998277396392256876600575199101877508492193840231864058421142729956336109921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1589796088299014446518166036909080940376826640845485308477011724097166019393904027291708487777167945614385511237459533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53951872975974643861364964826557221507824093689677409267472811487306843501266931059041 : Int) * (2710201813369108176889 : Int) * (1589796088299014446518166036909080940376826640845485308477011724097166019393904027291708487777167945614385511237459533401 : Int) = (146220463974146262709009556021176089708935598524035864852953373474351836160895909922444802726279673530703449 : Int) * 1449015860819790541343998277396392256876600575199101877508492193840231864058421142729956336109921 * 1097155753284561383333881 := rfl
  have hBridge15 : (q11EdgeS001G030082P02LogP4 * (q11EdgeS001G030082P02LogY ^ 2)) = N3.frac (146220463974146262709009556021176089708935598524035864852953373474351836160895909922444802726279673530703449) (1589796088299014446518166036909080940376826640845485308477011724097166019393904027291708487777167945614385511237459533401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1589796088299014446518166036909080940376826640845485308477011724097166019393904027291708487777167945614385511237459533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1589796088299014446518166036909080940376826640845485308477011724097166019393904027291708487777167945614385511237459533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (146220463974146262709009556021176089708935598524035864852953373474351836160895909922444802726279673530703449 : Int) * 1589796088299014446518166036909080940376826640845485308477011724097166019393904027291708487777167945614385511237459533401 = (146220463974146262709009556021176089708935598524035864852953373474351836160895909922444802726279673530703449 : Int) * 1589796088299014446518166036909080940376826640845485308477011724097166019393904027291708487777167945614385511237459533401 := rfl
  have hBridge19 : (q11EdgeS001G030082P02LogP4 * (q11EdgeS001G030082P02LogY ^ 2)) = q11EdgeS001G030082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P02LogY ^ 2) 4 q11EdgeS001G030082P02LogP4 q11EdgeS001G030082P02LogP5 q11EdgeS001G030082P02LogP4_exact hBridge19
theorem q11EdgeS001G030082P02LogP6_exact : (q11EdgeS001G030082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P02LogP6 := by
  have hBridge1 : q11EdgeS001G030082P02LogP6 = N3.frac (396286966614403555202492820821671868259263520570185258425416128516978467113579392822392507925560880463990945831609096826094390161) (1744253924826554258332677062599560596181494249109100173796723925700185989370048516985587016060304375828906611248851812798172981061597480054459281) := rfl
  have hBridge2 : q11EdgeS001G030082P02LogP5 = N3.frac (146220463974146262709009556021176089708935598524035864852953373474351836160895909922444802726279673530703449) (1589796088299014446518166036909080940376826640845485308477011724097166019393904027291708487777167945614385511237459533401) := rfl
  have hBridge3 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hInt4 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52059598667 : Int) * (-52059598667 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1047452029109 * 1047452029109 := rfl
  have hBridge8 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P02LogY ^ 2) = (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) := pow_two q11EdgeS001G030082P02LogY
  have hBridge10 : (q11EdgeS001G030082P02LogY ^ 2) = N3.frac (2710201813369108176889) (1097155753284561383333881) := hBridge9.trans hBridge8
  have hInt11 : (1589796088299014446518166036909080940376826640845485308477011724097166019393904027291708487777167945614385511237459533401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1744253924826554258332677062599560596181494249109100173796723925700185989370048516985587016060304375828906611248851812798172981061597480054459281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146220463974146262709009556021176089708935598524035864852953373474351836160895909922444802726279673530703449 : Int) * (2710201813369108176889 : Int) * (1744253924826554258332677062599560596181494249109100173796723925700185989370048516985587016060304375828906611248851812798172981061597480054459281 : Int) = (396286966614403555202492820821671868259263520570185258425416128516978467113579392822392507925560880463990945831609096826094390161 : Int) * 1589796088299014446518166036909080940376826640845485308477011724097166019393904027291708487777167945614385511237459533401 * 1097155753284561383333881 := rfl
  have hBridge15 : (q11EdgeS001G030082P02LogP5 * (q11EdgeS001G030082P02LogY ^ 2)) = N3.frac (396286966614403555202492820821671868259263520570185258425416128516978467113579392822392507925560880463990945831609096826094390161) (1744253924826554258332677062599560596181494249109100173796723925700185989370048516985587016060304375828906611248851812798172981061597480054459281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1744253924826554258332677062599560596181494249109100173796723925700185989370048516985587016060304375828906611248851812798172981061597480054459281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1744253924826554258332677062599560596181494249109100173796723925700185989370048516985587016060304375828906611248851812798172981061597480054459281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (396286966614403555202492820821671868259263520570185258425416128516978467113579392822392507925560880463990945831609096826094390161 : Int) * 1744253924826554258332677062599560596181494249109100173796723925700185989370048516985587016060304375828906611248851812798172981061597480054459281 = (396286966614403555202492820821671868259263520570185258425416128516978467113579392822392507925560880463990945831609096826094390161 : Int) * 1744253924826554258332677062599560596181494249109100173796723925700185989370048516985587016060304375828906611248851812798172981061597480054459281 := rfl
  have hBridge19 : (q11EdgeS001G030082P02LogP5 * (q11EdgeS001G030082P02LogY ^ 2)) = q11EdgeS001G030082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P02LogY ^ 2) 5 q11EdgeS001G030082P02LogP5 q11EdgeS001G030082P02LogP6 q11EdgeS001G030082P02LogP5_exact hBridge19
def q11EdgeS001G030082P02LogPositive : QI := ⟨((1414862598997 : Rat) / 1099511627776), ((1414862598999 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082P02LogPositive_exact : logPos q11EdgeS001G030082P02LogArgument q11EdgeS001G030082P02LogK = q11EdgeS001G030082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082P02LogArgument q11EdgeS001G030082P02LogK q11EdgeS001G030082P02LogDown q11EdgeS001G030082P02LogUp q11EdgeS001G030082P02LogY q11EdgeS001G030082P02LogH0 q11EdgeS001G030082P02LogP6 q11EdgeS001G030082P02LogPositive
    q11EdgeS001G030082P02LogDown_exact q11EdgeS001G030082P02LogUp_exact q11EdgeS001G030082P02LogY_exact q11EdgeS001G030082P02LogH0_exact q11EdgeS001G030082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P02LogDown = N3.frac (497696215221) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G030082P02LogUp = N3.frac (995392430443) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082P02LogY = N3.frac (-52059598667) (1047452029109) := rfl
  have hBridge7 : q11EdgeS001G030082P02LogH0 = N3.frac (5513186010356485458333919915481337375957219179025033185793970152245317962587240555331093148493899145574954575678511431188108) (5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465) := rfl
  have hBridge8 : q11EdgeS001G030082P02LogP6 = N3.frac (396286966614403555202492820821671868259263520570185258425416128516978467113579392822392507925560880463990945831609096826094390161) (1744253924826554258332677062599560596181494249109100173796723925700185989370048516985587016060304375828906611248851812798172981061597480054459281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (497696215221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497696215220 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1047452029109 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1047452029108 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-52059598667 : Int) * 1 < (0 : Int) * 1047452029109 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52059598666 rfl
  have hBridge16 : q11EdgeS001G030082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G030082P02LogY) = N3.frac (52059598667) (1047452029109) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-52059598667) (1047452029109))
  have hInt18 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5770039755104695273654688998725607857796976320204504261171618235591233997683891646371057648879220776724779577771260928426347950852041685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-52059598667 : Int) * (5513186010356485458333919915481337375957219179025033185793970152245317962587240555331093148493899145574954575678511431188108 : Int) * (5770039755104695273654688998725607857796976320204504261171618235591233997683891646371057648879220776724779577771260928426347950852041685 : Int) = (-287014251075677538561485421272876983920759725421398451998790531874468142062097864285522916616985825016606344176578584323624689463052036 : Int) * 1047452029109 * 5508643445956085057185445317889965458405704310529606593872845623996680257199877454565769910147886931553845796437797283234465 := rfl
  have hBridge22 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogH0) = N3.frac (-287014251075677538561485421272876983920759725421398451998790531874468142062097864285522916616985825016606344176578584323624689463052036) (5770039755104695273654688998725607857796976320204504261171618235591233997683891646371057648879220776724779577771260928426347950852041685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5770039755104695273654688998725607857796976320204504261171618235591233997683891646371057648879220776724779577771260928426347950852041685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5770039755104695273654688998725607857796976320204504261171618235591233997683891646371057648879220776724779577771260928426347950852041685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-287014251075677538561485421272876983920759725421398451998790531874468142062097864285522916616985825016606344176578584323624689463052036 : Int) * (5770039755104695273654688998725607857796976320204504261171618235591233997683891646371057648879220776724779577771260928426347950852041685 : Int) = (-574028502151355077122970842545753967841519450842796903997581063748936284124195728571045833233971650033212688353157168647249378926104072 : Int) * 1 * 5770039755104695273654688998725607857796976320204504261171618235591233997683891646371057648879220776724779577771260928426347950852041685 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogH0)) = N3.frac (-574028502151355077122970842545753967841519450842796903997581063748936284124195728571045833233971650033212688353157168647249378926104072) (5770039755104695273654688998725607857796976320204504261171618235591233997683891646371057648879220776724779577771260928426347950852041685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1744253924826554258332677062599560596181494249109100173796723925700185989370048516985587016060304375828906611248851812798172981061597480054459281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1827022312840911408775247160379931560802107908464941292560523028471347968144350023786329372079850389570139963769474875861899304100949709400044529707267210629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52059598667 : Int) * (396286966614403555202492820821671868259263520570185258425416128516978467113579392822392507925560880463990945831609096826094390161 : Int) * (1827022312840911408775247160379931560802107908464941292560523028471347968144350023786329372079850389570139963769474875861899304100949709400044529707267210629 : Int) = (20630540438908676825419756169924978637541354785877343559466844003062792893413801096175294373352316147830529385115306143592817444841773515387 : Int) * 1047452029109 * 1744253924826554258332677062599560596181494249109100173796723925700185989370048516985587016060304375828906611248851812798172981061597480054459281 := rfl
  have hBridge32 : ((-q11EdgeS001G030082P02LogY) * q11EdgeS001G030082P02LogP6) = N3.frac (20630540438908676825419756169924978637541354785877343559466844003062792893413801096175294373352316147830529385115306143592817444841773515387) (1827022312840911408775247160379931560802107908464941292560523028471347968144350023786329372079850389570139963769474875861899304100949709400044529707267210629) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1047452029109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-52059598667 : Int) * (-52059598667 : Int) * (1097155753284561383333881 : Int) = (2710201813369108176889 : Int) * 1047452029109 * 1047452029109 := rfl
  have hBridge37 : (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) = N3.frac (2710201813369108176889) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G030082P02LogY ^ 2) = (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogY) := pow_two q11EdgeS001G030082P02LogY
  have hBridge39 : (q11EdgeS001G030082P02LogY ^ 2) = N3.frac (2710201813369108176889) (1097155753284561383333881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1097155753284561383333881 - (2710201813369108176889 : Int) * 1) * (1097155753284561383333881 : Int) = (1094445551471192275156992 : Int) * 1 * 1097155753284561383333881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G030082P02LogY ^ 2)) = N3.frac (1094445551471192275156992) (1097155753284561383333881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1827022312840911408775247160379931560802107908464941292560523028471347968144350023786329372079850389570139963769474875861899304100949709400044529707267210629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1097155753284561383333881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1822509189548704600697309147287845016988493390320731742582791157270848599767576832382345160880763919339635117106054137108081503014508668973698228701341155328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1094445551471192275156992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (20630540438908676825419756169924978637541354785877343559466844003062792893413801096175294373352316147830529385115306143592817444841773515387 : Int) * 1097155753284561383333881 * (1822509189548704600697309147287845016988493390320731742582791157270848599767576832382345160880763919339635117106054137108081503014508668973698228701341155328 : Int) = (20630540438908676825419756169924978637541354785877343559466844003062792893413801096175294373352316147830529385115306143592817444841773515387 : Int) * 1827022312840911408775247160379931560802107908464941292560523028471347968144350023786329372079850389570139963769474875861899304100949709400044529707267210629 * (1094445551471192275156992 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G030082P02LogY) * q11EdgeS001G030082P02LogP6) / ((1 : Rat) - (q11EdgeS001G030082P02LogY ^ 2))) = N3.frac (20630540438908676825419756169924978637541354785877343559466844003062792893413801096175294373352316147830529385115306143592817444841773515387) (1822509189548704600697309147287845016988493390320731742582791157270848599767576832382345160880763919339635117106054137108081503014508668973698228701341155328) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1822509189548704600697309147287845016988493390320731742582791157270848599767576832382345160880763919339635117106054137108081503014508668973698228701341155328 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (911254594774352300348654573643922508494246695160365871291395578635424299883788416191172580440381959669817558553027068554040751507254334486849114350670577664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (20630540438908676825419756169924978637541354785877343559466844003062792893413801096175294373352316147830529385115306143592817444841773515387 : Int) * (911254594774352300348654573643922508494246695160365871291395578635424299883788416191172580440381959669817558553027068554040751507254334486849114350670577664 : Int) = (20630540438908676825419756169924978637541354785877343559466844003062792893413801096175294373352316147830529385115306143592817444841773515387 : Int) * 1 * 1822509189548704600697309147287845016988493390320731742582791157270848599767576832382345160880763919339635117106054137108081503014508668973698228701341155328 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G030082P02LogY) * q11EdgeS001G030082P02LogP6) / ((1 : Rat) - (q11EdgeS001G030082P02LogY ^ 2)))) = N3.frac (20630540438908676825419756169924978637541354785877343559466844003062792893413801096175294373352316147830529385115306143592817444841773515387) (911254594774352300348654573643922508494246695160365871291395578635424299883788416191172580440381959669817558553027068554040751507254334486849114350670577664) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G030082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G030082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G030082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G030082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((995392430443 : Int) * 549755813888 - (497696215221 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G030082P02LogUp - q11EdgeS001G030082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (995392430442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (497696215221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (995392430442 : Int) = (1 : Int) * 1099511627776 * (497696215221 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G030082P02LogUp - q11EdgeS001G030082P02LogDown) / q11EdgeS001G030082P02LogDown) = N3.frac (1) (995392430442) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5770039755104695273654688998725607857796976320204504261171618235591233997683891646371057648879220776724779577771260928426347950852041685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (911254594774352300348654573643922508494246695160365871291395578635424299883788416191172580440381959669817558553027068554040751507254334486849114350670577664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (116944339662708545211410670284303388590094992545580286815729099258212785151752846744533814489849018157626586680971807131101896443430972925812303008336057466880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-574028502151355077122970842545753967841519450842796903997581063748936284124195728571045833233971650033212688353157168647249378926104072 : Int) * 911254594774352300348654573643922508494246695160365871291395578635424299883788416191172580440381959669817558553027068554040751507254334486849114350670577664 - (20630540438908676825419756169924978637541354785877343559466844003062792893413801096175294373352316147830529385115306143592817444841773515387 : Int) * 5770039755104695273654688998725607857796976320204504261171618235591233997683891646371057648879220776724779577771260928426347950852041685) * (116944339662708545211410670284303388590094992545580286815729099258212785151752846744533814489849018157626586680971807131101896443430972925812303008336057466880 : Int) = (-11634128529578193179292589553632795676465709923063511602908506264743532439344378717028493036399058000821851349113597665950216038882486889451955070783355409321 : Int) * 5770039755104695273654688998725607857796976320204504261171618235591233997683891646371057648879220776724779577771260928426347950852041685 * 911254594774352300348654573643922508494246695160365871291395578635424299883788416191172580440381959669817558553027068554040751507254334486849114350670577664 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P02LogY) * q11EdgeS001G030082P02LogP6) / ((1 : Rat) - (q11EdgeS001G030082P02LogY ^ 2))))) = N3.frac (-11634128529578193179292589553632795676465709923063511602908506264743532439344378717028493036399058000821851349113597665950216038882486889451955070783355409321) (116944339662708545211410670284303388590094992545580286815729099258212785151752846744533814489849018157626586680971807131101896443430972925812303008336057466880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G030082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (116944339662708545211410670284303388590094992545580286815729099258212785151752846744533814489849018157626586680971807131101896443430972925812303008336057466880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11152681318541388054982249287062014445313929800565746957371625829526213183570179628804570626244451347124727886292629922018232006400201122838239956697088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-11634128529578193179292589553632795676465709923063511602908506264743532439344378717028493036399058000821851349113597665950216038882486889451955070783355409321 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 116944339662708545211410670284303388590094992545580286815729099258212785151752846744533814489849018157626586680971807131101896443430972925812303008336057466880) * (11152681318541388054982249287062014445313929800565746957371625829526213183570179628804570626244451347124727886292629922018232006400201122838239956697088000000000000000000000 : Int) = (14351382266018279484281081565351786742941912333667863741076815383767615088425031963282611557075695890284447642187164172530058174753849687887118811830005038241082959558489767 : Int) * 116944339662708545211410670284303388590094992545580286815729099258212785151752846744533814489849018157626586680971807131101896443430972925812303008336057466880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P02LogY) * q11EdgeS001G030082P02LogP6) / ((1 : Rat) - (q11EdgeS001G030082P02LogY ^ 2))))) + ((q11EdgeS001G030082P02LogK : Rat) * L2.lo)) = N3.frac (14351382266018279484281081565351786742941912333667863741076815383767615088425031963282611557075695890284447642187164172530058174753849687887118811830005038241082959558489767) (11152681318541388054982249287062014445313929800565746957371625829526213183570179628804570626244451347124727886292629922018232006400201122838239956697088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5770039755104695273654688998725607857796976320204504261171618235591233997683891646371057648879220776724779577771260928426347950852041685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (911254594774352300348654573643922508494246695160365871291395578635424299883788416191172580440381959669817558553027068554040751507254334486849114350670577664 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (350833018988125635634232010852910165770284977636740860447187297774638355455258540233601443469547054472879760042915421393305689330292918777436909025008172400640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-574028502151355077122970842545753967841519450842796903997581063748936284124195728571045833233971650033212688353157168647249378926104072 : Int) * 911254594774352300348654573643922508494246695160365871291395578635424299883788416191172580440381959669817558553027068554040751507254334486849114350670577664 + (20630540438908676825419756169924978637541354785877343559466844003062792893413801096175294373352316147830529385115306143592817444841773515387 : Int) * 5770039755104695273654688998725607857796976320204504261171618235591233997683891646371057648879220776724779577771260928426347950852041685) * (350833018988125635634232010852910165770284977636740860447187297774638355455258540233601443469547054472879760042915421393305689330292918777436909025008172400640 : Int) = (-34902385588734563652361630701217231456184878926956983901882333668676056528563253792734951180570329947488886566057359168343021577861730101886432684184459379973 : Int) * 5770039755104695273654688998725607857796976320204504261171618235591233997683891646371057648879220776724779577771260928426347950852041685 * 911254594774352300348654573643922508494246695160365871291395578635424299883788416191172580440381959669817558553027068554040751507254334486849114350670577664 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P02LogY) * q11EdgeS001G030082P02LogP6) / ((1 : Rat) - (q11EdgeS001G030082P02LogY ^ 2))))) = N3.frac (-34902385588734563652361630701217231456184878926956983901882333668676056528563253792734951180570329947488886566057359168343021577861730101886432684184459379973) (350833018988125635634232010852910165770284977636740860447187297774638355455258540233601443469547054472879760042915421393305689330292918777436909025008172400640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (350833018988125635634232010852910165770284977636740860447187297774638355455258540233601443469547054472879760042915421393305689330292918777436909025008172400640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (995392430442 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (350833018988125635634232010852910165770284977636740860447187297774638355455258540233601443469547054472879760042915421393305689330292918777436909025008172400640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-34902385588734563652361630701217231456184878926956983901882333668676056528563253792734951180570329947488886566057359168343021577861730101886432684184459379973 : Int) * 995392430442 + (1 : Int) * 350833018988125635634232010852910165770284977636740860447187297774638355455258540233601443469547054472879760042915421393305689330292918777436909025008172400640) * (350833018988125635634232010852910165770284977636740860447187297774638355455258540233601443469547054472879760042915421393305689330292918777436909025008172400640 : Int) = (-34902385588382106663280108706459646963433554888884683359262390275486726850835089195482177429570560494221446149488517976814683739550281053799305439784050722053 : Int) * 350833018988125635634232010852910165770284977636740860447187297774638355455258540233601443469547054472879760042915421393305689330292918777436909025008172400640 * 995392430442 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P02LogY) * q11EdgeS001G030082P02LogP6) / ((1 : Rat) - (q11EdgeS001G030082P02LogY ^ 2))))) + ((q11EdgeS001G030082P02LogUp - q11EdgeS001G030082P02LogDown) / q11EdgeS001G030082P02LogDown)) = N3.frac (-34902385588382106663280108706459646963433554888884683359262390275486726850835089195482177429570560494221446149488517976814683739550281053799305439784050722053) (350833018988125635634232010852910165770284977636740860447187297774638355455258540233601443469547054472879760042915421393305689330292918777436909025008172400640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G030082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (350833018988125635634232010852910165770284977636740860447187297774638355455258540233601443469547054472879760042915421393305689330292918777436909025008172400640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (33458043955624164164946747861186043335941789401697240872114877488578639550710538886413711878733354041374183658877889766054696019200603368514719870091264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-34902385588382106663280108706459646963433554888884683359262390275486726850835089195482177429570560494221446149488517976814683739550281053799305439784050722053 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 350833018988125635634232010852910165770284977636740860447187297774638355455258540233601443469547054472879760042915421393305689330292918777436909025008172400640) * (33458043955624164164946747861186043335941789401697240872114877488578639550710538886413711878733354041374183658877889766054696019200603368514719870091264000000000000000000000 : Int) = (43054146798088452885683527707722134152435665027394780014601190710973994727793065169246998717565849056648107520142822733996207458181742779457175827811277602465184019099245579 : Int) * 350833018988125635634232010852910165770284977636740860447187297774638355455258540233601443469547054472879760042915421393305689330292918777436909025008172400640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P02LogY) * q11EdgeS001G030082P02LogP6) / ((1 : Rat) - (q11EdgeS001G030082P02LogY ^ 2))))) + ((q11EdgeS001G030082P02LogUp - q11EdgeS001G030082P02LogDown) / q11EdgeS001G030082P02LogDown)) + ((q11EdgeS001G030082P02LogK : Rat) * L2.hi)) = N3.frac (43054146798088452885683527707722134152435665027394780014601190710973994727793065169246998717565849056648107520142822733996207458181742779457175827811277602465184019099245579) (33458043955624164164946747861186043335941789401697240872114877488578639550710538886413711878733354041374183658877889766054696019200603368514719870091264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11152681318541388054982249287062014445313929800565746957371625829526213183570179628804570626244451347124727886292629922018232006400201122838239956697088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1414862598997 : Int) * 11152681318541388054982249287062014445313929800565746957371625829526213183570179628804570626244451347124727886292629922018232006400201122838239956697088000000000000000000000 ≤ (14351382266018279484281081565351786742941912333667863741076815383767615088425031963282611557075695890284447642187164172530058174753849687887118811830005038241082959558489767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8620777348681836048257079390855263809381089410474788513694547542035261137113776995739988331396210391861425838867195817262239688765716588345221453113516781210661994408968192 rfl
  have hInt115 : (14351382266018279484281081565351786742941912333667863741076815383767615088425031963282611557075695890284447642187164172530058174753849687887118811830005038241082959558489767 : Int) * 1099511627776 < ((1414862598997 : Int)+1) * 11152681318541388054982249287062014445313929800565746957371625829526213183570179628804570626244451347124727886292629922018232006400201122838239956697088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2531903969859552006725169896206750635932840390090958443677078287490952046456402633064582294848240955263302047425434104755992317634484534493018503583571218789338005591031807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P02LogY) * q11EdgeS001G030082P02LogP6) / ((1 : Rat) - (q11EdgeS001G030082P02LogY ^ 2))))) + ((q11EdgeS001G030082P02LogK : Rat) * L2.lo))) = N3.frac (1414862598997) 1099511627776 := root129_rdn_cert (1414862598997 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (33458043955624164164946747861186043335941789401697240872114877488578639550710538886413711878733354041374183658877889766054696019200603368514719870091264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1414862598999 : Int)-1) * 33458043955624164164946747861186043335941789401697240872114877488578639550710538886413711878733354041374183658877889766054696019200603368514719870091264000000000000000000000 < (43054146798088452885683527707722134152435665027394780014601190710973994727793065169246998717565849056648107520142822733996207458181742779457175827811277602465184019099245579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29363747859407949162078685954321990463780553773500537778090673935647045902767395944392477534310418881549561541695309406989260379003849703379417521751639207193379859861602303 rfl
  have hInt119 : (43054146798088452885683527707722134152435665027394780014601190710973994727793065169246998717565849056648107520142822733996207458181742779457175827811277602465184019099245579 : Int) * 1099511627776 ≤ (1414862598999 : Int) * 33458043955624164164946747861186043335941789401697240872114877488578639550710538886413711878733354041374183658877889766054696019200603368514719870091264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4094296096216215002868061906864052872161235628196703094024203552931593647943142942021234344422935159824622117182580359065435640196753665135302348339624792806620140138397696 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P02LogY) * q11EdgeS001G030082P02LogP6) / ((1 : Rat) - (q11EdgeS001G030082P02LogY ^ 2))))) + ((q11EdgeS001G030082P02LogUp - q11EdgeS001G030082P02LogDown) / q11EdgeS001G030082P02LogDown)) + ((q11EdgeS001G030082P02LogK : Rat) * L2.hi))) = N3.frac (1414862598999) 1099511627776 := root129_rup_cert (1414862598999 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G030082P02LogPositive.lo = N3.frac (1414862598997) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G030082P02LogPositive.hi = N3.frac (1414862598999) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1414862598997 : Int) * 1099511627776 = (1414862598997 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P02LogY) * q11EdgeS001G030082P02LogP6) / ((1 : Rat) - (q11EdgeS001G030082P02LogY ^ 2))))) + ((q11EdgeS001G030082P02LogK : Rat) * L2.lo))) = q11EdgeS001G030082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1414862598999 : Int) * 1099511627776 = (1414862598999 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G030082P02LogY * q11EdgeS001G030082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P02LogY) * q11EdgeS001G030082P02LogP6) / ((1 : Rat) - (q11EdgeS001G030082P02LogY ^ 2))))) + ((q11EdgeS001G030082P02LogUp - q11EdgeS001G030082P02LogDown) / q11EdgeS001G030082P02LogDown)) + ((q11EdgeS001G030082P02LogK : Rat) * L2.hi))) = q11EdgeS001G030082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G030082P02LogValue : QI := ⟨((1414862598997 : Rat) / 1099511627776), ((1414862598999 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082P02LogValue_exact : logI q11EdgeS001G030082P02LogArgument = q11EdgeS001G030082P02LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082P02LogArgument q11EdgeS001G030082P02LogK q11EdgeS001G030082P02LogPositive q11EdgeS001G030082P02LogValue q11EdgeS001G030082P02LogK_exact q11EdgeS001G030082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P02LogArgument = N3.frac (145698597008106298124020030174175272537721) (40234709613440722488007594507218025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt7 : (0 : Int) * 40234709613440722488007594507218025000000 < (145698597008106298124020030174175272537721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145698597008106298124020030174175272537720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P02LogPositive.lo = N3.frac (1414862598997) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G030082P02LogPositive.hi = N3.frac (1414862598999) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G030082P02LogValue.lo = N3.frac (1414862598997) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G030082P02LogValue.hi = N3.frac (1414862598999) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1414862598997 : Int) * 1099511627776 = (1414862598997 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G030082P02LogPositive.lo = q11EdgeS001G030082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1414862598999 : Int) * 1099511627776 = (1414862598999 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G030082P02LogPositive.hi = q11EdgeS001G030082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082P02AtanMagnitude : Rat := ((380899037553134947061 : Rat) / 24789517930000000000)
def q11EdgeS001G030082P02AtanReduced : Rat := ((24789517930000000000 : Rat) / 380899037553134947061)
def q11EdgeS001G030082P02AtanRatio : Rat := ((24789517930000000000 : Rat) / 380899037553134947061)
def q11EdgeS001G030082P02AtanDown : Rat := ((71557973435 : Rat) / 1099511627776)
def q11EdgeS001G030082P02AtanUp : Rat := ((17889493359 : Rat) / 274877906944)
def q11EdgeS001G030082P02AtanIndex : Nat := 0
theorem q11EdgeS001G030082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082P02AtanArgument = q11EdgeS001G030082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082P02AtanArgument = N3.frac (380899037553134947061) (24789517930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (0 : Int) * 24789517930000000000 ≤ (380899037553134947061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380899037553134947061 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082P02AtanMagnitude = N3.frac (380899037553134947061) (24789517930000000000) := rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (380899037553134947061 : Int) * 24789517930000000000 = (380899037553134947061 : Int) * 24789517930000000000 := rfl
  have hBridge11 : q11EdgeS001G030082P02AtanArgument = q11EdgeS001G030082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082P02AtanMagnitude = q11EdgeS001G030082P02AtanReduced := by
  have hBridge1 : q11EdgeS001G030082P02AtanMagnitude = N3.frac (380899037553134947061) (24789517930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (1 : Int) * 24789517930000000000 < (380899037553134947061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356109519623134947060 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (380899037553134947061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (380899037553134947061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24789517930000000000 * (380899037553134947061 : Int) = (24789517930000000000 : Int) * 1 * (380899037553134947061 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082P02AtanMagnitude) = N3.frac (24789517930000000000) (380899037553134947061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082P02AtanReduced = N3.frac (24789517930000000000) (380899037553134947061) := rfl
  have hInt14 : (380899037553134947061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (380899037553134947061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24789517930000000000 : Int) * 380899037553134947061 = (24789517930000000000 : Int) * 380899037553134947061 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082P02AtanMagnitude) = q11EdgeS001G030082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082P02AtanIndex_exact : atIdx q11EdgeS001G030082P02AtanReduced = q11EdgeS001G030082P02AtanIndex := by
  have hBridge1 : q11EdgeS001G030082P02AtanReduced = N3.frac (24789517930000000000) (380899037553134947061) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (380899037553134947061 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 380899037553134947060 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24789517930000000000 : Int) * 8 < (1 : Int) * 380899037553134947061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182582894113134947060 rfl
  have hBridge13 : q11EdgeS001G030082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082P02AtanIndex]
theorem q11EdgeS001G030082P02AtanRatio_exact : (q11EdgeS001G030082P02AtanReduced - (q11EdgeS001G030082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082P02AtanReduced * ((q11EdgeS001G030082P02AtanIndex : Rat) / 4)) = q11EdgeS001G030082P02AtanRatio := by
  have hBridge1 : q11EdgeS001G030082P02AtanReduced = N3.frac (24789517930000000000) (380899037553134947061) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (380899037553134947061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (380899037553134947061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24789517930000000000 : Int) * 1 - (0 : Int) * 380899037553134947061) * (380899037553134947061 : Int) = (24789517930000000000 : Int) * 380899037553134947061 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082P02AtanReduced - ((q11EdgeS001G030082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (24789517930000000000) (380899037553134947061) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (380899037553134947061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24789517930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 380899037553134947061 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082P02AtanReduced * ((q11EdgeS001G030082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082P02AtanReduced * ((q11EdgeS001G030082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (380899037553134947061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (380899037553134947061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24789517930000000000 : Int) * 1 * (380899037553134947061 : Int) = (24789517930000000000 : Int) * 380899037553134947061 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P02AtanReduced - ((q11EdgeS001G030082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P02AtanReduced * ((q11EdgeS001G030082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24789517930000000000) (380899037553134947061) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082P02AtanRatio = N3.frac (24789517930000000000) (380899037553134947061) := rfl
  have hInt35 : (380899037553134947061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (380899037553134947061 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24789517930000000000 : Int) * 380899037553134947061 = (24789517930000000000 : Int) * 380899037553134947061 := rfl
  have hBridge38 : ((q11EdgeS001G030082P02AtanReduced - ((q11EdgeS001G030082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P02AtanReduced * ((q11EdgeS001G030082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082P02AtanDown_exact : rdn q11EdgeS001G030082P02AtanRatio = q11EdgeS001G030082P02AtanDown := by
  have hBridge1 : q11EdgeS001G030082P02AtanRatio = N3.frac (24789517930000000000) (380899037553134947061) := rfl
  have hInt2 : 0 < (380899037553134947061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (71557973435 : Int) * 380899037553134947061 ≤ (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 352340080918830675465 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 < ((71557973435 : Int)+1) * 380899037553134947061 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28558956634304271595 rfl
  have hBridge5 : (rdn q11EdgeS001G030082P02AtanRatio) = N3.frac (71557973435) 1099511627776 := root129_rdn_cert (71557973435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71557973435 : Int) * 1099511627776 = (71557973435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082P02AtanRatio) = q11EdgeS001G030082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082P02AtanUp_exact : rup q11EdgeS001G030082P02AtanRatio = q11EdgeS001G030082P02AtanUp := by
  have hBridge1 : q11EdgeS001G030082P02AtanRatio = N3.frac (24789517930000000000) (380899037553134947061) := rfl
  have hInt2 : 0 < (380899037553134947061 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((71557973436 : Int)-1) * 380899037553134947061 < (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 352340080918830675464 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 ≤ (71557973436 : Int) * 380899037553134947061 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28558956634304271596 rfl
  have hBridge5 : (rup q11EdgeS001G030082P02AtanRatio) = N3.frac (71557973436) 1099511627776 := root129_rup_cert (71557973436 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P02AtanUp = N3.frac (17889493359) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (71557973436 : Int) * 274877906944 = (17889493359 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082P02AtanRatio) = q11EdgeS001G030082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082P02AtanH0 : Rat := ((1786979024240835533130487268632438468091164313501298713115401682799019392168873727972278761000667028598811300472660049249593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G030082P02AtanH1 : Rat := ((492162842248467089132123133442892552048376889488817486938419235650141659684708687460320638367717471 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G030082P02AtanH2 : Rat := ((1220732754341154527927200125090172317688593695015414366430569868862395350893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G030082P02AtanH3 : Rat := ((144213656439791870930941589588693639124950379246799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G030082P02AtanH4 : Rat := ((13252099123701803430474911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G030082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P02AtanP1 : Rat := ((5120543562124165699225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G030082P02AtanP2 : Rat := ((26219966371611239587591021399764033165600625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G030082P02AtanP3 : Rat := ((134260480003266052895265835470828188150704399634939141820222015625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G030082P02AtanP4 : Rat := ((687486636528424272503894593840147035796703288387334844366298856803686462064817000390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G030082P02AtanP5 : Rat := ((3520305270722019197506746308797677775062051798752505568410593834559024660772903796178310769031419051259765625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G030082P02AtanP6 : Rat := ((18025876490707403658858228697343511423731024918609483949049290668770514291085421744105095441185238638068474483216311165937744140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G030082P02AtanH6_exact : hsum (-q11EdgeS001G030082P02AtanDown ^ 2) 6 0 = q11EdgeS001G030082P02AtanH6 := by
  have hBridge1 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71557973435 : Int) * (71557973435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5120543562124165699225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02AtanDown ^ 2) = (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) := pow_two q11EdgeS001G030082P02AtanDown
  have hBridge8 : (q11EdgeS001G030082P02AtanDown ^ 2) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P02AtanDown ^ 2)) = N3.frac (-5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082P02AtanH5_exact : hsum (-q11EdgeS001G030082P02AtanDown ^ 2) 5 1 = q11EdgeS001G030082P02AtanH5 := by
  have hBridge1 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71557973435 : Int) * (71557973435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5120543562124165699225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02AtanDown ^ 2) = (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) := pow_two q11EdgeS001G030082P02AtanDown
  have hBridge8 : (q11EdgeS001G030082P02AtanDown ^ 2) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P02AtanDown ^ 2)) = N3.frac (-5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5120543562124165699225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH6)) = q11EdgeS001G030082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P02AtanDown ^ 2) 5 0 q11EdgeS001G030082P02AtanH6 q11EdgeS001G030082P02AtanH5 q11EdgeS001G030082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e70a35b83e6ab895 : q11EdgeS001G030082P02AtanH4 = N3.frac (13252099123701803430474911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P02AtanH4_exact : hsum (-q11EdgeS001G030082P02AtanDown ^ 2) 4 2 = q11EdgeS001G030082P02AtanH4 := by
  have hBridge1 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71557973435 : Int) * (71557973435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5120543562124165699225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02AtanDown ^ 2) = (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) := pow_two q11EdgeS001G030082P02AtanDown
  have hBridge8 : (q11EdgeS001G030082P02AtanDown ^ 2) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P02AtanDown ^ 2)) = N3.frac (-5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P02AtanH4 = N3.frac (13252099123701803430474911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e70a35b83e6ab895
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5120543562124165699225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5120543562124165699225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH5) = N3.frac (-5120543562124165699225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5120543562124165699225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13252099123701803430474911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH5)) = N3.frac (13252099123701803430474911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13252099123701803430474911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13252099123701803430474911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH5)) = q11EdgeS001G030082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P02AtanDown ^ 2) 4 1 q11EdgeS001G030082P02AtanH5 q11EdgeS001G030082P02AtanH4 q11EdgeS001G030082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8a74e43ddc36fce6 : q11EdgeS001G030082P02AtanH3 = N3.frac (144213656439791870930941589588693639124950379246799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P02AtanH3_exact : hsum (-q11EdgeS001G030082P02AtanDown ^ 2) 3 3 = q11EdgeS001G030082P02AtanH3 := by
  have hBridge1 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71557973435 : Int) * (71557973435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5120543562124165699225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02AtanDown ^ 2) = (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) := pow_two q11EdgeS001G030082P02AtanDown
  have hBridge8 : (q11EdgeS001G030082P02AtanDown ^ 2) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P02AtanDown ^ 2)) = N3.frac (-5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P02AtanH3 = N3.frac (144213656439791870930941589588693639124950379246799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a74e43ddc36fce6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P02AtanH4 = N3.frac (13252099123701803430474911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e70a35b83e6ab895
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5120543562124165699225 : Int) * (13252099123701803430474911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-67857950852502567317601264316911402998134643975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH4) = N3.frac (-67857950852502567317601264316911402998134643975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-67857950852502567317601264316911402998134643975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144213656439791870930941589588693639124950379246799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH4)) = N3.frac (144213656439791870930941589588693639124950379246799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144213656439791870930941589588693639124950379246799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144213656439791870930941589588693639124950379246799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH4)) = q11EdgeS001G030082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P02AtanDown ^ 2) 3 2 q11EdgeS001G030082P02AtanH4 q11EdgeS001G030082P02AtanH3 q11EdgeS001G030082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cb342c4e4321a286 : q11EdgeS001G030082P02AtanH2 = N3.frac (1220732754341154527927200125090172317688593695015414366430569868862395350893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P02AtanH2_exact : hsum (-q11EdgeS001G030082P02AtanDown ^ 2) 2 4 = q11EdgeS001G030082P02AtanH2 := by
  have hBridge1 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71557973435 : Int) * (71557973435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5120543562124165699225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02AtanDown ^ 2) = (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) := pow_two q11EdgeS001G030082P02AtanDown
  have hBridge8 : (q11EdgeS001G030082P02AtanDown ^ 2) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P02AtanDown ^ 2)) = N3.frac (-5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P02AtanH2 = N3.frac (1220732754341154527927200125090172317688593695015414366430569868862395350893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb342c4e4321a286
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P02AtanH3 = N3.frac (144213656439791870930941589588693639124950379246799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8a74e43ddc36fce6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5120543562124165699225 : Int) * (144213656439791870930941589588693639124950379246799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-738452310053162494805008584934042755970529103877914309540645726678030775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH3) = N3.frac (-738452310053162494805008584934042755970529103877914309540645726678030775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-738452310053162494805008584934042755970529103877914309540645726678030775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220732754341154527927200125090172317688593695015414366430569868862395350893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH3)) = N3.frac (1220732754341154527927200125090172317688593695015414366430569868862395350893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220732754341154527927200125090172317688593695015414366430569868862395350893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220732754341154527927200125090172317688593695015414366430569868862395350893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH3)) = q11EdgeS001G030082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P02AtanDown ^ 2) 2 3 q11EdgeS001G030082P02AtanH3 q11EdgeS001G030082P02AtanH2 q11EdgeS001G030082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fe672707793c2812 : q11EdgeS001G030082P02AtanH1 = N3.frac (492162842248467089132123133442892552048376889488817486938419235650141659684708687460320638367717471) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P02AtanH1_exact : hsum (-q11EdgeS001G030082P02AtanDown ^ 2) 1 5 = q11EdgeS001G030082P02AtanH1 := by
  have hBridge1 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71557973435 : Int) * (71557973435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5120543562124165699225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02AtanDown ^ 2) = (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) := pow_two q11EdgeS001G030082P02AtanDown
  have hBridge8 : (q11EdgeS001G030082P02AtanDown ^ 2) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P02AtanDown ^ 2)) = N3.frac (-5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P02AtanH1 = N3.frac (492162842248467089132123133442892552048376889488817486938419235650141659684708687460320638367717471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe672707793c2812
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P02AtanH2 = N3.frac (1220732754341154527927200125090172317688593695015414366430569868862395350893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_cb342c4e4321a286
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5120543562124165699225 : Int) * (1220732754341154527927200125090172317688593695015414366430569868862395350893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1250163049263139901126880682273986424847855175569302919347375756791096970619279594983603714631585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH2) = N3.frac (-1250163049263139901126880682273986424847855175569302919347375756791096970619279594983603714631585) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1250163049263139901126880682273986424847855175569302919347375756791096970619279594983603714631585 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492162842248467089132123133442892552048376889488817486938419235650141659684708687460320638367717471 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH2)) = N3.frac (492162842248467089132123133442892552048376889488817486938419235650141659684708687460320638367717471) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492162842248467089132123133442892552048376889488817486938419235650141659684708687460320638367717471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492162842248467089132123133442892552048376889488817486938419235650141659684708687460320638367717471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH2)) = q11EdgeS001G030082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P02AtanDown ^ 2) 1 4 q11EdgeS001G030082P02AtanH2 q11EdgeS001G030082P02AtanH1 q11EdgeS001G030082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b9daecb891d16353 : q11EdgeS001G030082P02AtanH0 = N3.frac (1786979024240835533130487268632438468091164313501298713115401682799019392168873727972278761000667028598811300472660049249593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P02AtanH0_exact : hsum (-q11EdgeS001G030082P02AtanDown ^ 2) 0 6 = q11EdgeS001G030082P02AtanH0 := by
  have hBridge1 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (71557973435 : Int) * (71557973435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5120543562124165699225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P02AtanDown ^ 2) = (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) := pow_two q11EdgeS001G030082P02AtanDown
  have hBridge8 : (q11EdgeS001G030082P02AtanDown ^ 2) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P02AtanDown ^ 2)) = N3.frac (-5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P02AtanH0 = N3.frac (1786979024240835533130487268632438468091164313501298713115401682799019392168873727972278761000667028598811300472660049249593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b9daecb891d16353
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P02AtanH1 = N3.frac (492162842248467089132123133442892552048376889488817486938419235650141659684708687460320638367717471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fe672707793c2812
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5120543562124165699225 : Int) * (492162842248467089132123133442892552048376889488817486938419235650141659684708687460320638367717471 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2520141273392119501064717565648760819321800929353181276245251283649409888797219906065468822468488586269597704453963659975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH1) = N3.frac (-2520141273392119501064717565648760819321800929353181276245251283649409888797219906065468822468488586269597704453963659975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2520141273392119501064717565648760819321800929353181276245251283649409888797219906065468822468488586269597704453963659975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786979024240835533130487268632438468091164313501298713115401682799019392168873727972278761000667028598811300472660049249593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH1)) = N3.frac (1786979024240835533130487268632438468091164313501298713115401682799019392168873727972278761000667028598811300472660049249593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786979024240835533130487268632438468091164313501298713115401682799019392168873727972278761000667028598811300472660049249593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786979024240835533130487268632438468091164313501298713115401682799019392168873727972278761000667028598811300472660049249593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P02AtanDown ^ 2)) * q11EdgeS001G030082P02AtanH1)) = q11EdgeS001G030082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P02AtanDown ^ 2) 0 5 q11EdgeS001G030082P02AtanH1 q11EdgeS001G030082P02AtanH0 q11EdgeS001G030082P02AtanH1_exact hBridge33
theorem q11EdgeS001G030082P02AtanP0_exact : (q11EdgeS001G030082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P02AtanP0 := by
  have hBridge1 : q11EdgeS001G030082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_7e86b684f43bfcdb : q11EdgeS001G030082P02AtanP1 = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P02AtanP1_exact : (q11EdgeS001G030082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P02AtanP1 := by
  have hBridge1 : q11EdgeS001G030082P02AtanP1 = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e86b684f43bfcdb
  have hBridge2 : q11EdgeS001G030082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71557973435 : Int) * (71557973435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5120543562124165699225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P02AtanDown ^ 2) = (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) := pow_two q11EdgeS001G030082P02AtanDown
  have hBridge10 : (q11EdgeS001G030082P02AtanDown ^ 2) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5120543562124165699225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5120543562124165699225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P02AtanP0 * (q11EdgeS001G030082P02AtanDown ^ 2)) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5120543562124165699225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5120543562124165699225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P02AtanP0 * (q11EdgeS001G030082P02AtanDown ^ 2)) = q11EdgeS001G030082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P02AtanDown ^ 2) 0 q11EdgeS001G030082P02AtanP0 q11EdgeS001G030082P02AtanP1 q11EdgeS001G030082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7f89568c7aec6cb9 : q11EdgeS001G030082P02AtanP2 = N3.frac (26219966371611239587591021399764033165600625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P02AtanP2_exact : (q11EdgeS001G030082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P02AtanP2 := by
  have hBridge1 : q11EdgeS001G030082P02AtanP2 = N3.frac (26219966371611239587591021399764033165600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7f89568c7aec6cb9
  have hBridge2 : q11EdgeS001G030082P02AtanP1 = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_7e86b684f43bfcdb
  have hBridge3 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71557973435 : Int) * (71557973435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5120543562124165699225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P02AtanDown ^ 2) = (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) := pow_two q11EdgeS001G030082P02AtanDown
  have hBridge10 : (q11EdgeS001G030082P02AtanDown ^ 2) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5120543562124165699225 : Int) * (5120543562124165699225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (26219966371611239587591021399764033165600625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P02AtanP1 * (q11EdgeS001G030082P02AtanDown ^ 2)) = N3.frac (26219966371611239587591021399764033165600625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26219966371611239587591021399764033165600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (26219966371611239587591021399764033165600625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P02AtanP1 * (q11EdgeS001G030082P02AtanDown ^ 2)) = q11EdgeS001G030082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P02AtanDown ^ 2) 1 q11EdgeS001G030082P02AtanP1 q11EdgeS001G030082P02AtanP2 q11EdgeS001G030082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e7827bf42ee470ba : q11EdgeS001G030082P02AtanP3 = N3.frac (134260480003266052895265835470828188150704399634939141820222015625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P02AtanP3_exact : (q11EdgeS001G030082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P02AtanP3 := by
  have hBridge1 : q11EdgeS001G030082P02AtanP3 = N3.frac (134260480003266052895265835470828188150704399634939141820222015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7827bf42ee470ba
  have hBridge2 : q11EdgeS001G030082P02AtanP2 = N3.frac (26219966371611239587591021399764033165600625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7f89568c7aec6cb9
  have hBridge3 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71557973435 : Int) * (71557973435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5120543562124165699225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P02AtanDown ^ 2) = (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) := pow_two q11EdgeS001G030082P02AtanDown
  have hBridge10 : (q11EdgeS001G030082P02AtanDown ^ 2) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26219966371611239587591021399764033165600625 : Int) * (5120543562124165699225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (134260480003266052895265835470828188150704399634939141820222015625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P02AtanP2 * (q11EdgeS001G030082P02AtanDown ^ 2)) = N3.frac (134260480003266052895265835470828188150704399634939141820222015625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134260480003266052895265835470828188150704399634939141820222015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (134260480003266052895265835470828188150704399634939141820222015625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P02AtanP2 * (q11EdgeS001G030082P02AtanDown ^ 2)) = q11EdgeS001G030082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P02AtanDown ^ 2) 2 q11EdgeS001G030082P02AtanP2 q11EdgeS001G030082P02AtanP3 q11EdgeS001G030082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e3c7297352303d0d : q11EdgeS001G030082P02AtanP4 = N3.frac (687486636528424272503894593840147035796703288387334844366298856803686462064817000390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P02AtanP4_exact : (q11EdgeS001G030082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P02AtanP4 := by
  have hBridge1 : q11EdgeS001G030082P02AtanP4 = N3.frac (687486636528424272503894593840147035796703288387334844366298856803686462064817000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e3c7297352303d0d
  have hBridge2 : q11EdgeS001G030082P02AtanP3 = N3.frac (134260480003266052895265835470828188150704399634939141820222015625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e7827bf42ee470ba
  have hBridge3 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71557973435 : Int) * (71557973435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5120543562124165699225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P02AtanDown ^ 2) = (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) := pow_two q11EdgeS001G030082P02AtanDown
  have hBridge10 : (q11EdgeS001G030082P02AtanDown ^ 2) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134260480003266052895265835470828188150704399634939141820222015625 : Int) * (5120543562124165699225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (687486636528424272503894593840147035796703288387334844366298856803686462064817000390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P02AtanP3 * (q11EdgeS001G030082P02AtanDown ^ 2)) = N3.frac (687486636528424272503894593840147035796703288387334844366298856803686462064817000390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (687486636528424272503894593840147035796703288387334844366298856803686462064817000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (687486636528424272503894593840147035796703288387334844366298856803686462064817000390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P02AtanP3 * (q11EdgeS001G030082P02AtanDown ^ 2)) = q11EdgeS001G030082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P02AtanDown ^ 2) 3 q11EdgeS001G030082P02AtanP3 q11EdgeS001G030082P02AtanP4 q11EdgeS001G030082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_287f993e73ee93ef : q11EdgeS001G030082P02AtanP5 = N3.frac (3520305270722019197506746308797677775062051798752505568410593834559024660772903796178310769031419051259765625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P02AtanP5_exact : (q11EdgeS001G030082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P02AtanP5 := by
  have hBridge1 : q11EdgeS001G030082P02AtanP5 = N3.frac (3520305270722019197506746308797677775062051798752505568410593834559024660772903796178310769031419051259765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_287f993e73ee93ef
  have hBridge2 : q11EdgeS001G030082P02AtanP4 = N3.frac (687486636528424272503894593840147035796703288387334844366298856803686462064817000390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e3c7297352303d0d
  have hBridge3 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71557973435 : Int) * (71557973435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5120543562124165699225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P02AtanDown ^ 2) = (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) := pow_two q11EdgeS001G030082P02AtanDown
  have hBridge10 : (q11EdgeS001G030082P02AtanDown ^ 2) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (687486636528424272503894593840147035796703288387334844366298856803686462064817000390625 : Int) * (5120543562124165699225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3520305270722019197506746308797677775062051798752505568410593834559024660772903796178310769031419051259765625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P02AtanP4 * (q11EdgeS001G030082P02AtanDown ^ 2)) = N3.frac (3520305270722019197506746308797677775062051798752505568410593834559024660772903796178310769031419051259765625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3520305270722019197506746308797677775062051798752505568410593834559024660772903796178310769031419051259765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3520305270722019197506746308797677775062051798752505568410593834559024660772903796178310769031419051259765625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P02AtanP4 * (q11EdgeS001G030082P02AtanDown ^ 2)) = q11EdgeS001G030082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P02AtanDown ^ 2) 4 q11EdgeS001G030082P02AtanP4 q11EdgeS001G030082P02AtanP5 q11EdgeS001G030082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_546e9ed642d607fc : q11EdgeS001G030082P02AtanP6 = N3.frac (18025876490707403658858228697343511423731024918609483949049290668770514291085421744105095441185238638068474483216311165937744140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P02AtanP6_exact : (q11EdgeS001G030082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P02AtanP6 := by
  have hBridge1 : q11EdgeS001G030082P02AtanP6 = N3.frac (18025876490707403658858228697343511423731024918609483949049290668770514291085421744105095441185238638068474483216311165937744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_546e9ed642d607fc
  have hBridge2 : q11EdgeS001G030082P02AtanP5 = N3.frac (3520305270722019197506746308797677775062051798752505568410593834559024660772903796178310769031419051259765625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_287f993e73ee93ef
  have hBridge3 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (71557973435 : Int) * (71557973435 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5120543562124165699225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P02AtanDown ^ 2) = (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanDown) := pow_two q11EdgeS001G030082P02AtanDown
  have hBridge10 : (q11EdgeS001G030082P02AtanDown ^ 2) = N3.frac (5120543562124165699225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3520305270722019197506746308797677775062051798752505568410593834559024660772903796178310769031419051259765625 : Int) * (5120543562124165699225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18025876490707403658858228697343511423731024918609483949049290668770514291085421744105095441185238638068474483216311165937744140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P02AtanP5 * (q11EdgeS001G030082P02AtanDown ^ 2)) = N3.frac (18025876490707403658858228697343511423731024918609483949049290668770514291085421744105095441185238638068474483216311165937744140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18025876490707403658858228697343511423731024918609483949049290668770514291085421744105095441185238638068474483216311165937744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18025876490707403658858228697343511423731024918609483949049290668770514291085421744105095441185238638068474483216311165937744140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P02AtanP5 * (q11EdgeS001G030082P02AtanDown ^ 2)) = q11EdgeS001G030082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P02AtanDown ^ 2) 5 q11EdgeS001G030082P02AtanP5 q11EdgeS001G030082P02AtanP6 q11EdgeS001G030082P02AtanP5_exact hBridge19
def q11EdgeS001G030082P02AtanSeries : QI := ⟨((154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205 : Rat) / (693 * 2 ^ 520)), ((154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS001G030082P02AtanShifted : QI := ⟨((154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205 : Rat) / (693 * 2 ^ 520)), ((154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS001G030082P02AtanPositive : QI := ⟨((341586108297014505662246653129146097230320923426293564359083321312530586375183304579219401906464574968600316362767922111489621887005590993096637420249131339640974531805401389 : Rat) / (66089630126953125 * 2 ^ 520)), ((341586108297220833985604631325597945929522401886626291810018400750239267029854375989598693427468680228506782366614542961786109892283023133004320933410532661159232102454963923 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS001G030082P02AtanValue : QI := ⟨((413912906855 : Rat) / 274877906944), ((827825813711 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_a1ef9eb115ced3e4 : q11EdgeS001G030082P02AtanSeries.lo = N3.frac (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe75c3d310e79f1b : q11EdgeS001G030082P02AtanSeries.hi = N3.frac (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P02AtanSeries_exact : atser q11EdgeS001G030082P02AtanRatio = q11EdgeS001G030082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082P02AtanRatio q11EdgeS001G030082P02AtanDown q11EdgeS001G030082P02AtanUp q11EdgeS001G030082P02AtanH0 q11EdgeS001G030082P02AtanP6 q11EdgeS001G030082P02AtanSeries
    q11EdgeS001G030082P02AtanDown_exact q11EdgeS001G030082P02AtanUp_exact q11EdgeS001G030082P02AtanH0_exact q11EdgeS001G030082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P02AtanDown = N3.frac (71557973435) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G030082P02AtanUp = N3.frac (17889493359) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G030082P02AtanH0 = N3.frac (1786979024240835533130487268632438468091164313501298713115401682799019392168873727972278761000667028598811300472660049249593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b9daecb891d16353
  have hBridge7 : q11EdgeS001G030082P02AtanP6 = N3.frac (18025876490707403658858228697343511423731024918609483949049290668770514291085421744105095441185238638068474483216311165937744140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_546e9ed642d607fc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (71557973435 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71557973435 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (71557973435 : Int) * (1786979024240835533130487268632438468091164313501298713115401682799019392168873727972278761000667028598811300472660049249593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (127872597545527930121955470357405740678939631103745945151111599707086526108870113260109739996100445249754124311800410747988167578561955 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanH0) = N3.frac (127872597545527930121955470357405740678939631103745945151111599707086526108870113260109739996100445249754124311800410747988167578561955) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (71557973435 : Int) * (18025876490707403658858228697343511423731024918609483949049290668770514291085421744105095441185238638068474483216311165937744140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1289895191064631415378398931555661645528963709711180489565128035181473845752778466480443787428472911377039476780968147770866972078670654296875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanP6) = N3.frac (1289895191064631415378398931555661645528963709711180489565128035181473845752778466480443787428472911377039476780968147770866972078670654296875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1289895191064631415378398931555661645528963709711180489565128035181473845752778466480443787428472911377039476780968147770866972078670654296875 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (99222707004971647336799917811973972732997208439321576120394464244728757365598343575418752879113300875156882829305242136220536313743896484375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanP6) / (13 : Rat)) = N3.frac (99222707004971647336799917811973972732997208439321576120394464244728757365598343575418752879113300875156882829305242136220536313743896484375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : ((127872597545527930121955470357405740678939631103745945151111599707086526108870113260109739996100445249754124311800410747988167578561955 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (99222707004971647336799917811973972732997208439321576120394464244728757365598343575418752879113300875156882829305242136220536313743896484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanH0) - ((q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanP6) / (13 : Rat))) = N3.frac (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt37 : ((127872597545527930121955470357405740678939631103745945151111599707086526108870113260109739996100445249754124311800410747988167578561955 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (99222707004971647336799917811973972732997208439321576120394464244728757365598343575418752879113300875156882829305242136220536313743896484375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (154588484793979040568338559857806503760287554693083265667653069394537914386211024958205588262120043089748645144163458565313372201661715152404217161954000805955 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanH0) + ((q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanP6) / (13 : Rat))) = N3.frac (154588484793979040568338559857806503760287554693083265667653069394537914386211024958205588262120043089748645144163458565313372201661715152404217161954000805955) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17889493359 : Int) * 1099511627776 - (71557973435 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G030082P02AtanUp - q11EdgeS001G030082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt47 : ((154588484793979040568338559857806503760287554693083265667653069394537914386211024958205588262120043089748645144163458565313372201661715152404217161954000805955 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanH0) + ((q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P02AtanUp - q11EdgeS001G030082P02AtanDown)) = N3.frac (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082P02AtanSeries.lo = N3.frac (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1ef9eb115ced3e4
  have hBridge52 : q11EdgeS001G030082P02AtanSeries.hi = N3.frac (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe75c3d310e79f1b
  have hInt53 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanH0) - ((q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanP6) / (13 : Rat))) = q11EdgeS001G030082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanH0) + ((q11EdgeS001G030082P02AtanDown * q11EdgeS001G030082P02AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P02AtanUp - q11EdgeS001G030082P02AtanDown)) = q11EdgeS001G030082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_2c18bb269a7ddba6 : q11EdgeS001G030082P02AtanShifted.lo = N3.frac (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_208841f4e13833fd : q11EdgeS001G030082P02AtanShifted.hi = N3.frac (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P02AtanShifted_exact : atanS q11EdgeS001G030082P02AtanReduced = q11EdgeS001G030082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082P02AtanReduced q11EdgeS001G030082P02AtanRatio q11EdgeS001G030082P02AtanIndex q11EdgeS001G030082P02AtanSeries q11EdgeS001G030082P02AtanShifted
    q11EdgeS001G030082P02AtanIndex_exact q11EdgeS001G030082P02AtanRatio_exact q11EdgeS001G030082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P02AtanSeries.lo = N3.frac (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a1ef9eb115ced3e4
  have hBridge5 : q11EdgeS001G030082P02AtanSeries.hi = N3.frac (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_fe75c3d310e79f1b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt8 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt9 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082P02AtanSeries.lo) = N3.frac (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt13 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : ((0 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923 : Int) * 1) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923 : Int) * 1 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082P02AtanSeries.hi) = N3.frac (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082P02AtanShifted.lo = N3.frac (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c18bb269a7ddba6
  have hBridge17 : q11EdgeS001G030082P02AtanShifted.hi = N3.frac (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_208841f4e13833fd
  have hInt18 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt19 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt20 : (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082P02AtanSeries.lo) = q11EdgeS001G030082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt24 : (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082P02AtanSeries.hi) = q11EdgeS001G030082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_5e30b4246ea94003 : q11EdgeS001G030082P02AtanPositive.lo = N3.frac (341586108297014505662246653129146097230320923426293564359083321312530586375183304579219401906464574968600316362767922111489621887005590993096637420249131339640974531805401389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a01bb5d177eb700 : q11EdgeS001G030082P02AtanPositive.hi = N3.frac (341586108297220833985604631325597945929522401886626291810018400750239267029854375989598693427468680228506782366614542961786109892283023133004320933410532661159232102454963923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P02AtanPositive_exact : atanP q11EdgeS001G030082P02AtanMagnitude = q11EdgeS001G030082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082P02AtanMagnitude q11EdgeS001G030082P02AtanReduced q11EdgeS001G030082P02AtanShifted q11EdgeS001G030082P02AtanPositive
    q11EdgeS001G030082P02AtanReduced_exact q11EdgeS001G030082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P02AtanMagnitude = N3.frac (380899037553134947061) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (1 : Int) * 24789517930000000000 < (380899037553134947061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 356109519623134947060 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082P02AtanShifted.lo = N3.frac (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c18bb269a7ddba6
  have hBridge24 : q11EdgeS001G030082P02AtanShifted.hi = N3.frac (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_208841f4e13833fd
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (154588484796142412313707542474153950640534218942967044180519894402083310159231407573207685836863415219171645080177218628580506991328260599549963943671259897923 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (341586108297014505662246653129146097230320923426293564359083321312530586375183304579219401906464574968600316362767922111489621887005590993096637420249131339640974531805401389 : Int) * 100000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P02AtanShifted.hi) = N3.frac (341586108297014505662246653129146097230320923426293564359083321312530586375183304579219401906464574968600316362767922111489621887005590993096637420249131339640974531805401389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt42 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt43 : ((314159265358979323847 : Int) * ((693 * 2 ^ 520 : Nat) : Int) - (154588484793978903045666650967103294955601467297157057733522172494833411519483581764147879542815847559357154693128445597873770784596114350740886312913473462205 : Int) * 200000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (341586108297220833985604631325597945929522401886626291810018400750239267029854375989598693427468680228506782366614542961786109892283023133004320933410532661159232102454963923 : Int) * 200000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P02AtanShifted.lo) = N3.frac (341586108297220833985604631325597945929522401886626291810018400750239267029854375989598693427468680228506782366614542961786109892283023133004320933410532661159232102454963923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082P02AtanPositive.lo = N3.frac (341586108297014505662246653129146097230320923426293564359083321312530586375183304579219401906464574968600316362767922111489621887005590993096637420249131339640974531805401389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e30b4246ea94003
  have hBridge46 : q11EdgeS001G030082P02AtanPositive.hi = N3.frac (341586108297220833985604631325597945929522401886626291810018400750239267029854375989598693427468680228506782366614542961786109892283023133004320933410532661159232102454963923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a01bb5d177eb700
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (341586108297014505662246653129146097230320923426293564359083321312530586375183304579219401906464574968600316362767922111489621887005590993096637420249131339640974531805401389 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (341586108297014505662246653129146097230320923426293564359083321312530586375183304579219401906464574968600316362767922111489621887005590993096637420249131339640974531805401389 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P02AtanShifted.hi) = q11EdgeS001G030082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt52 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt53 : (341586108297220833985604631325597945929522401886626291810018400750239267029854375989598693427468680228506782366614542961786109892283023133004320933410532661159232102454963923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (341586108297220833985604631325597945929522401886626291810018400750239267029854375989598693427468680228506782366614542961786109892283023133004320933410532661159232102454963923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P02AtanShifted.lo) = q11EdgeS001G030082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082P02AtanValue_exact : atanI q11EdgeS001G030082P02AtanArgument = q11EdgeS001G030082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082P02AtanArgument q11EdgeS001G030082P02AtanMagnitude q11EdgeS001G030082P02AtanPositive q11EdgeS001G030082P02AtanValue
    q11EdgeS001G030082P02AtanMagnitude_exact q11EdgeS001G030082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P02AtanArgument = N3.frac (380899037553134947061) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (0 : Int) * 24789517930000000000 ≤ (380899037553134947061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380899037553134947061 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P02AtanPositive.lo = N3.frac (341586108297014505662246653129146097230320923426293564359083321312530586375183304579219401906464574968600316362767922111489621887005590993096637420249131339640974531805401389) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e30b4246ea94003
  have hBridge10 : q11EdgeS001G030082P02AtanPositive.hi = N3.frac (341586108297220833985604631325597945929522401886626291810018400750239267029854375989598693427468680228506782366614542961786109892283023133004320933410532661159232102454963923) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5a01bb5d177eb700
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1655651627420 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (341586108297014505662246653129146097230320923426293564359083321312530586375183304579219401906464574968600316362767922111489621887005590993096637420249131339640974531805401389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 199324414521590894882556650182251416356731952091704711645266290162420310301367944805799373885956375699625371013800148508658130523571237907687630269971966892316365288441380864 rfl
  have hInt13 : (341586108297014505662246653129146097230320923426293564359083321312530586375183304579219401906464574968600316362767922111489621887005590993096637420249131339640974531805401389 : Int) * 1099511627776 < ((1655651627420 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 27521554605611736709357395807901204891881341699079678265925801646641761789476001847611243512228782390931076196239764412280625355058619830908036691971789907683634711558619135 rfl
  have hBridge14 : (rdn q11EdgeS001G030082P02AtanPositive.lo) = N3.frac (1655651627420) 1099511627776 := root129_rdn_cert (1655651627420 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt16 : ((1655651627422 : Int)-1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) < (341586108297220833985604631325597945929522401886626291810018400750239267029854375989598693427468680228506782366614542961786109892283023133004320933410532661159232102454963923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 199338836066011752427731475055584568414358064444308687589012460656109302494594919973247424785973203006072892350352974486368065272217450094622650143765127300452188709084725247 rfl
  have hInt17 : (341586108297220833985604631325597945929522401886626291810018400750239267029854375989598693427468680228506782366614542961786109892283023133004320933410532661159232102454963923 : Int) * 1099511627776 ≤ (1655651627422 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27507133061190879164182570934568052834255229346475702322179631152952769596249026680163192612211955084483554859686938434570690606412407643973016818178629499547811290915274752 rfl
  have hBridge18 : (rup q11EdgeS001G030082P02AtanPositive.hi) = N3.frac (1655651627422) 1099511627776 := root129_rup_cert (1655651627422 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082P02AtanValue.lo = N3.frac (413912906855) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G030082P02AtanValue.hi = N3.frac (827825813711) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1655651627420 : Int) * 274877906944 = (413912906855 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082P02AtanPositive.lo) = q11EdgeS001G030082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1655651627422 : Int) * 549755813888 = (827825813711 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082P02AtanPositive.hi) = q11EdgeS001G030082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082P02 : EV := ⟨⟨((-539919333589 : Rat) / 1099511627776), ((-539919333585 : Rat) / 1099511627776)⟩, ⟨((1414862598997 : Rat) / 2199023255552), ((1414862598999 : Rat) / 2199023255552)⟩, ⟨((413912906855 : Rat) / 274877906944), ((827825813711 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G030082P02AtU_exact : edge q11EdgeS001G030082P02U q11EdgeS001G030082Y = q11EdgeS001G030082P02 := by
  refine q11Edge082_exact q11EdgeS001G030082P02U q11EdgeS001G030082Y q11EdgeS001G030082P02LogArgument q11EdgeS001G030082P02AtanArgument q11EdgeS001G030082P02LogValue q11EdgeS001G030082P02AtanValue q11EdgeS001G030082P02
    q11EdgeS001G030082P02LogArgument_exact q11EdgeS001G030082P02AtanArgument_exact q11EdgeS001G030082P02LogValue_exact q11EdgeS001G030082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P02U = N3.frac (380899037553134947061) (200585915790318445000) := rfl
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
  have hInt18 : (0 : Int) * 200585915790318445000 ≤ (380899037553134947061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380899037553134947061 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082P02LogValue.lo = N3.frac (1414862598997) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G030082P02LogValue.hi = N3.frac (1414862598999) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1414862598997 : Int) * (2199023255552 : Int) = (1414862598997 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P02LogValue.lo) = N3.frac (1414862598997) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1414862598999 : Int) * (2199023255552 : Int) = (1414862598999 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P02LogValue.hi) = N3.frac (1414862598999) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082P02AtanValue.lo = N3.frac (413912906855) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G030082P02AtanValue.hi = N3.frac (827825813711) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1414862598997 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-784160656555 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P02LogValue.lo) - (1 : Rat)) = N3.frac (-784160656555) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (88218618711821077985338851328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (380899037553134947061 : Int) * (-784160656555 : Int) * (88218618711821077985338851328000 : Int) = (-59737207873766780157173785526971 : Int) * 200585915790318445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P02LogValue.lo) - (1 : Rat))) = N3.frac (-59737207873766780157173785526971) (88218618711821077985338851328000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86150994835762771470057472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (413912906855 : Int) * (86150994835762771470057472 : Int) = (16032345978031941265859375 : Int) * 40117183158063689 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082P02AtanValue.lo) = N3.frac (16032345978031941265859375) (86150994835762771470057472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (88218618711821077985338851328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86150994835762771470057472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (88218618711821077985338851328000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-59737207873766780157173785526971 : Int) * 86150994835762771470057472 + (16032345978031941265859375 : Int) * 88218618711821077985338851328000) * (88218618711821077985338851328000 : Int) = (-43320085592262072300933785526971 : Int) * 88218618711821077985338851328000 * 86150994835762771470057472 := rfl
  have hBridge57 : ((q11EdgeS001G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P02AtanValue.lo)) = N3.frac (-43320085592262072300933785526971) (88218618711821077985338851328000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1414862598999 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-784160656553 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P02LogValue.hi) - (1 : Rat)) = N3.frac (-784160656553) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (380899037553134947061 : Int) * (-784160656553 : Int) * (441093093559105389926694256640000 : Int) = (-298686039368072102710762657740733 : Int) * 200585915790318445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P02LogValue.hi) - (1 : Rat))) = N3.frac (-298686039368072102710762657740733) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (827825813711 : Int) * (172301989671525542940114944 : Int) = (32064691956102616153484375 : Int) * 40117183158063689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082P02AtanValue.hi) = N3.frac (32064691956102616153484375) (172301989671525542940114944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-298686039368072102710762657740733 : Int) * 172301989671525542940114944 + (32064691956102616153484375 : Int) * 441093093559105389926694256640000) * (441093093559105389926694256640000 : Int) = (-216600427960449405357842657740733 : Int) * 441093093559105389926694256640000 * 172301989671525542940114944 := rfl
  have hBridge77 : ((q11EdgeS001G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P02AtanValue.hi)) = N3.frac (-216600427960449405357842657740733) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (88218618711821077985338851328000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-539919333589 : Int) * 88218618711821077985338851328000 ≤ (-43320085592262072300933785526971 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 84805916861043071810953495445504 rfl
  have hInt80 : (-43320085592262072300933785526971 : Int) * 1099511627776 < ((-539919333589 : Int)+1) * 88218618711821077985338851328000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3412701850778006174385355882495 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P02AtanValue.lo))) = N3.frac (-539919333589) 1099511627776 := root129_rdn_cert (-539919333589 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441093093559105389926694256640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-539919333585 : Int)-1) * 441093093559105389926694256640000 < (-216600427960449405357842657740733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47381598068604056839068101640191 rfl
  have hInt84 : (-216600427960449405357842657740733 : Int) * 1099511627776 ≤ (-539919333585 : Int) * 441093093559105389926694256640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393711495490501333087626154999808 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P02AtanValue.hi))) = N3.frac (-539919333585) 1099511627776 := root129_rup_cert (-539919333585 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082P02.g.lo = N3.frac (-539919333589) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-539919333589 : Int) * 1099511627776 = (-539919333589 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P02AtanValue.lo))) = q11EdgeS001G030082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082P02.g.hi = N3.frac (-539919333585) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-539919333585 : Int) * 1099511627776 = (-539919333585 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P02AtanValue.hi))) = q11EdgeS001G030082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082P02.l.lo = N3.frac (1414862598997) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1414862598997 : Int) * 2199023255552 = (1414862598997 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P02LogValue.lo) = q11EdgeS001G030082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082P02.l.hi = N3.frac (1414862598999) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1414862598999 : Int) * 2199023255552 = (1414862598999 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P02LogValue.hi) = q11EdgeS001G030082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082P02.a.lo = N3.frac (413912906855) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (413912906855 : Int) * 274877906944 = (413912906855 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G030082P02AtanValue.lo = q11EdgeS001G030082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082P02.a.hi = N3.frac (827825813711) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (827825813711 : Int) * 549755813888 = (827825813711 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G030082P02AtanValue.hi = q11EdgeS001G030082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082P02_exact : edge (q11EdgeS001G030082X - pinnedEdge 2) q11EdgeS001G030082Y = q11EdgeS001G030082P02 := by
  rw [q11EdgeS001G030082P02U_exact]
  exact q11EdgeS001G030082P02AtU_exact

end Li2Lean.P0.Q11Data
end
