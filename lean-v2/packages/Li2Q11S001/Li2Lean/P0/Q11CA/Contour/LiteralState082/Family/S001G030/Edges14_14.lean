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
def q11EdgeS001G030082E0U : Rat := ((481191995448294169561 : Rat) / 200585915790318445000)
def q11EdgeS001G030082E0LogArgument : Rat := ((232160256682712948281719390852386618932721 : Rat) / 40234709613440722488007594507218025000000)
def q11EdgeS001G030082E0AtanArgument : Rat := ((481191995448294169561 : Rat) / 24789517930000000000)
theorem q11EdgeS001G030082E0U_exact : q11EdgeS001G030082X = q11EdgeS001G030082E0U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : q11EdgeS001G030082E0U = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481191995448294169561 : Int) * 200585915790318445000 = (481191995448294169561 : Int) * 200585915790318445000 := rfl
  have hBridge6 : q11EdgeS001G030082X = q11EdgeS001G030082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G030082E0LogArgument_exact : q11EdgeS001G030082E0U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082E0LogArgument := by
  have hBridge1 : q11EdgeS001G030082E0U = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hInt2 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (481191995448294169561 : Int) * (481191995448294169561 : Int) * (40234709613440722488007594507218025000000 : Int) = (231545736483511156796819390852386618932721 : Int) * 200585915790318445000 * 200585915790318445000 := rfl
  have hBridge6 : (q11EdgeS001G030082E0U * q11EdgeS001G030082E0U) = N3.frac (231545736483511156796819390852386618932721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0U ^ 2) = (q11EdgeS001G030082E0U * q11EdgeS001G030082E0U) := pow_two q11EdgeS001G030082E0U
  have hBridge8 : (q11EdgeS001G030082E0U ^ 2) = N3.frac (231545736483511156796819390852386618932721) (40234709613440722488007594507218025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((231545736483511156796819390852386618932721 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 40234709613440722488007594507218025000000) * (40234709613440722488007594507218025000000 : Int) = (232160256682712948281719390852386618932721 : Int) * 40234709613440722488007594507218025000000 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082E0U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (232160256682712948281719390852386618932721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082E0LogArgument = N3.frac (232160256682712948281719390852386618932721) (40234709613440722488007594507218025000000) := rfl
  have hInt23 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (232160256682712948281719390852386618932721 : Int) * 40234709613440722488007594507218025000000 = (232160256682712948281719390852386618932721 : Int) * 40234709613440722488007594507218025000000 := rfl
  have hBridge26 : ((q11EdgeS001G030082E0U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082E0AtanArgument_exact : q11EdgeS001G030082E0U / q11EdgeS001G030082Y = q11EdgeS001G030082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G030082E0U = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (481191995448294169561 : Int) * 40117183158063689 * (24789517930000000000 : Int) = (481191995448294169561 : Int) * 200585915790318445000 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082E0U / q11EdgeS001G030082Y) = N3.frac (481191995448294169561) (24789517930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082E0AtanArgument = N3.frac (481191995448294169561) (24789517930000000000) := rfl
  have hInt10 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (481191995448294169561 : Int) * 24789517930000000000 = (481191995448294169561 : Int) * 24789517930000000000 := rfl
  have hBridge13 : (q11EdgeS001G030082E0U / q11EdgeS001G030082Y) = q11EdgeS001G030082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082E0LogK : Int := 3
def q11EdgeS001G030082E0LogDown : Rat := ((793043196355 : Rat) / 1099511627776)
def q11EdgeS001G030082E0LogUp : Rat := ((198260799089 : Rat) / 274877906944)
def q11EdgeS001G030082E0LogY : Rat := ((-306468431421 : Rat) / 1892554824131)
theorem q11EdgeS001G030082E0LogK_exact : logRed q11EdgeS001G030082E0LogArgument = q11EdgeS001G030082E0LogK := by
  have hBridge1 : q11EdgeS001G030082E0LogArgument = N3.frac (232160256682712948281719390852386618932721) (40234709613440722488007594507218025000000) := rfl
  have hInt2 : (40234709613440722488007594507218025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5486815282349240057635038715920848622319 : Int) * 232160256682712948281719390852386618932721 + (31659739974743148443970536817053112303000 : Int) * 40234709613440722488007594507218025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082E0LogArgument.num = (232160256682712948281719390852386618932721 : Int) ∧ q11EdgeS001G030082E0LogArgument.den = (40234709613440722488007594507218025000000 : Nat) := N3.canonical hInt2 (-5486815282349240057635038715920848622319) (31659739974743148443970536817053112303000) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 232160256682712948281719390852386618932721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (232160256682712948281719390852386618932721 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 232160256682712948281719390852386618932721 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (232160256682712948281719390852386618932721 : Int) * 1 * (321877676907525779904060756057744200000000 : Int) = (232160256682712948281719390852386618932721 : Int) * 40234709613440722488007594507218025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082E0LogArgument / pow2z (3 : Int)) = N3.frac (232160256682712948281719390852386618932721) (321877676907525779904060756057744200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (232160256682712948281719390852386618932721 : Int) * 3 ≤ (4 : Int) * 321877676907525779904060756057744200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 591029937581964274771084851673816943201837 rfl
  have hBridge42 : (q11EdgeS001G030082E0LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (321877676907525779904060756057744200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321877676907525779904060756057744199999999 rfl
  have hInt45 : (2 : Int) * 321877676907525779904060756057744200000000 ≤ (232160256682712948281719390852386618932721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52725416233087285037036660441671456798163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G030082E0LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 134 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G030082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082E0LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 232160256682712948281719390852386618932721 : Int) - (Nat.log2 40234709613440722488007594507218025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G030082E0LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G030082E0LogDown_exact : rdn (q11EdgeS001G030082E0LogArgument / pow2z q11EdgeS001G030082E0LogK) = q11EdgeS001G030082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G030082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G030082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E0LogArgument = N3.frac (232160256682712948281719390852386618932721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (321877676907525779904060756057744200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232160256682712948281719390852386618932721 : Int) * 1 * (321877676907525779904060756057744200000000 : Int) = (232160256682712948281719390852386618932721 : Int) * 40234709613440722488007594507218025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082E0LogArgument / pow2z q11EdgeS001G030082E0LogK) = N3.frac (232160256682712948281719390852386618932721) (321877676907525779904060756057744200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (321877676907525779904060756057744200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (793043196355 : Int) * 321877676907525779904060756057744200000000 ≤ (232160256682712948281719390852386618932721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37479475304822432019386198234695538858496 rfl
  have hInt18 : (232160256682712948281719390852386618932721 : Int) * 1099511627776 < ((793043196355 : Int)+1) * 321877676907525779904060756057744200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284398201602703347884674557823048661141503 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082E0LogArgument / pow2z q11EdgeS001G030082E0LogK)) = N3.frac (793043196355) 1099511627776 := root129_rdn_cert (793043196355 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082E0LogDown = N3.frac (793043196355) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793043196355 : Int) * 1099511627776 = (793043196355 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082E0LogArgument / pow2z q11EdgeS001G030082E0LogK)) = q11EdgeS001G030082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082E0LogUp_exact : rup (q11EdgeS001G030082E0LogArgument / pow2z q11EdgeS001G030082E0LogK) = q11EdgeS001G030082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G030082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G030082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E0LogArgument = N3.frac (232160256682712948281719390852386618932721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (321877676907525779904060756057744200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (232160256682712948281719390852386618932721 : Int) * 1 * (321877676907525779904060756057744200000000 : Int) = (232160256682712948281719390852386618932721 : Int) * 40234709613440722488007594507218025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082E0LogArgument / pow2z q11EdgeS001G030082E0LogK) = N3.frac (232160256682712948281719390852386618932721) (321877676907525779904060756057744200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (321877676907525779904060756057744200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((793043196356 : Int)-1) * 321877676907525779904060756057744200000000 < (232160256682712948281719390852386618932721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37479475304822432019386198234695538858495 rfl
  have hInt18 : (232160256682712948281719390852386618932721 : Int) * 1099511627776 ≤ (793043196356 : Int) * 321877676907525779904060756057744200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 284398201602703347884674557823048661141504 rfl
  have hBridge19 : (rup (q11EdgeS001G030082E0LogArgument / pow2z q11EdgeS001G030082E0LogK)) = N3.frac (793043196356) 1099511627776 := root129_rup_cert (793043196356 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082E0LogUp = N3.frac (198260799089) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (793043196356 : Int) * 274877906944 = (198260799089 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082E0LogArgument / pow2z q11EdgeS001G030082E0LogK)) = q11EdgeS001G030082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082E0LogY_exact : logCoordinate q11EdgeS001G030082E0LogDown = q11EdgeS001G030082E0LogY := by
  have hBridge1 : q11EdgeS001G030082E0LogDown = N3.frac (793043196355) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((793043196355 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-306468431421 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082E0LogDown - (1 : Rat)) = N3.frac (-306468431421) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((793043196355 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1892554824131 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082E0LogDown + (1 : Rat)) = N3.frac (1892554824131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-306468431421 : Int) * 1099511627776 * (1892554824131 : Int) = (-306468431421 : Int) * 1099511627776 * (1892554824131 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082E0LogDown - (1 : Rat)) / (q11EdgeS001G030082E0LogDown + (1 : Rat))) = N3.frac (-306468431421) (1892554824131) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082E0LogDown = ((q11EdgeS001G030082E0LogDown - (1 : Rat)) / (q11EdgeS001G030082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082E0LogDown = N3.frac (-306468431421) (1892554824131) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hInt23 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-306468431421 : Int) * 1892554824131 = (-306468431421 : Int) * 1892554824131 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082E0LogDown = q11EdgeS001G030082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082E0LogH0 : Rat := ((228973573693573305770883293860326717085806607494426711129484211543885851833765562110243644296117945286960847663682229362474732 : Rat) / 226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385)
def q11EdgeS001G030082E0LogH1 : Rat := ((64380874817966674484269611597207012880704350503333879327986693742231175347278911972572155892535092801 : Rat) / 190094581280560578119523607192725946836677032189343143455474890586365027355196084722349801401061568355)
def q11EdgeS001G030082E0LogH2 : Rat := ((3605845493058877870285294753484408420406534606207213117044193508322522506592 : Rat) / 17690965856840812319090722421402450215406734115529398331020374179802999988185)
def q11EdgeS001G030082E0LogH3 : Rat := ((144059270063785174744179096186157387129779623240551 : Rat) / 987835436990161990925548123710463154281802531565917)
def q11EdgeS001G030082E0LogH4 : Rat := ((40244707480875557359669940 : Rat) / 354594612471810513650610939)
def q11EdgeS001G030082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082E0LogP1 : Rat := ((93922899457648180079241 : Rat) / 3581763762341520339905161)
def q11EdgeS001G030082E0LogP2 : Rat := ((8821511042531488799674585609159398869039136081 : Rat) / 12829031649222882999033092515720300704958474435921)
def q11EdgeS001G030082E0LogP3 : Rat := ((828541894712218201014931135418628095138481065748237721023512762194521 : Rat) / 45950560667118993036599279016629740819238270429946489171481491376111688281)
def q11EdgeS001G030082E0LogP4 : Rat := ((77819057073504994394339846260127398714546792090384307490691275153521472313098516410836038561 : Rat) / 164584053056762405298288837396299521070716045185578479182229342499017339701468471621082079135118241)
def q11EdgeS001G030082E0LogP5 : Rat := ((7308991473403795009667294359006915599828102531624598310175316252134778664152638063354916939006393203762527511612201 : Rat) / 589501197098005714084282307344015172878750682165740019258388939633709637573441072745393891721147551653043326303426461141801)
def q11EdgeS001G030082E0LogP6 : Rat := ((686481671293312470927622296295586063469006895416427888499535433233587109271067950895737512834908253197028122687969553439298095991842419441 : Rat) / 2111454025622583078383425602986969132137347722274537935660707250264441654320202490241294675599102187002322868903327321132258137366216003584112734961)
theorem q11EdgeS001G030082E0LogH6_exact : hsum (q11EdgeS001G030082E0LogY ^ 2) 6 0 = q11EdgeS001G030082E0LogH6 := by
  have hBridge1 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hInt2 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306468431421 : Int) * (-306468431421 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1892554824131 * 1892554824131 := rfl
  have hBridge6 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0LogY ^ 2) = (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) := pow_two q11EdgeS001G030082E0LogY
  have hBridge8 : (q11EdgeS001G030082E0LogY ^ 2) = N3.frac (93922899457648180079241) (3581763762341520339905161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082E0LogH5_exact : hsum (q11EdgeS001G030082E0LogY ^ 2) 5 1 = q11EdgeS001G030082E0LogH5 := by
  have hBridge1 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hInt2 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306468431421 : Int) * (-306468431421 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1892554824131 * 1892554824131 := rfl
  have hBridge6 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0LogY ^ 2) = (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) := pow_two q11EdgeS001G030082E0LogY
  have hBridge8 : (q11EdgeS001G030082E0LogY ^ 2) = N3.frac (93922899457648180079241) (3581763762341520339905161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93922899457648180079241 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3581763762341520339905161 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH6)) = q11EdgeS001G030082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082E0LogY ^ 2) 5 0 q11EdgeS001G030082E0LogH6 q11EdgeS001G030082E0LogH5 q11EdgeS001G030082E0LogH6_exact hBridge32
theorem q11EdgeS001G030082E0LogH4_exact : hsum (q11EdgeS001G030082E0LogY ^ 2) 4 2 = q11EdgeS001G030082E0LogH4 := by
  have hBridge1 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hInt2 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306468431421 : Int) * (-306468431421 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1892554824131 * 1892554824131 := rfl
  have hBridge6 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0LogY ^ 2) = (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) := pow_two q11EdgeS001G030082E0LogY
  have hBridge8 : (q11EdgeS001G030082E0LogY ^ 2) = N3.frac (93922899457648180079241) (3581763762341520339905161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E0LogH4 = N3.frac (40244707480875557359669940) (354594612471810513650610939) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39399401385756723738956771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93922899457648180079241 : Int) * (1 : Int) * (39399401385756723738956771 : Int) = (93922899457648180079241 : Int) * 3581763762341520339905161 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH5) = N3.frac (93922899457648180079241) (39399401385756723738956771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39399401385756723738956771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (354594612471810513650610939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39399401385756723738956771 + (93922899457648180079241 : Int) * 9) * (354594612471810513650610939 : Int) = (40244707480875557359669940 : Int) * 9 * 39399401385756723738956771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH5)) = N3.frac (40244707480875557359669940) (354594612471810513650610939) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (354594612471810513650610939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354594612471810513650610939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40244707480875557359669940 : Int) * 354594612471810513650610939 = (40244707480875557359669940 : Int) * 354594612471810513650610939 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH5)) = q11EdgeS001G030082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082E0LogY ^ 2) 4 1 q11EdgeS001G030082E0LogH5 q11EdgeS001G030082E0LogH4 q11EdgeS001G030082E0LogH5_exact hBridge32
theorem q11EdgeS001G030082E0LogH3_exact : hsum (q11EdgeS001G030082E0LogY ^ 2) 3 3 = q11EdgeS001G030082E0LogH3 := by
  have hBridge1 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hInt2 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306468431421 : Int) * (-306468431421 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1892554824131 * 1892554824131 := rfl
  have hBridge6 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0LogY ^ 2) = (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) := pow_two q11EdgeS001G030082E0LogY
  have hBridge8 : (q11EdgeS001G030082E0LogY ^ 2) = N3.frac (93922899457648180079241) (3581763762341520339905161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E0LogH3 = N3.frac (144059270063785174744179096186157387129779623240551) (987835436990161990925548123710463154281802531565917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082E0LogH4 = N3.frac (40244707480875557359669940) (354594612471810513650610939) := rfl
  have hInt19 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (354594612471810513650610939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141119348141451712989364017672923307754543218795131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93922899457648180079241 : Int) * (40244707480875557359669940 : Int) * (141119348141451712989364017672923307754543218795131 : Int) = (419988846047637393545011216176297053605200635060 : Int) * 3581763762341520339905161 * 354594612471810513650610939 := rfl
  have hBridge23 : ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH4) = N3.frac (419988846047637393545011216176297053605200635060) (141119348141451712989364017672923307754543218795131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141119348141451712989364017672923307754543218795131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (987835436990161990925548123710463154281802531565917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141119348141451712989364017672923307754543218795131 + (419988846047637393545011216176297053605200635060 : Int) * 7) * (987835436990161990925548123710463154281802531565917 : Int) = (144059270063785174744179096186157387129779623240551 : Int) * 7 * 141119348141451712989364017672923307754543218795131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH4)) = N3.frac (144059270063785174744179096186157387129779623240551) (987835436990161990925548123710463154281802531565917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (987835436990161990925548123710463154281802531565917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (987835436990161990925548123710463154281802531565917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144059270063785174744179096186157387129779623240551 : Int) * 987835436990161990925548123710463154281802531565917 = (144059270063785174744179096186157387129779623240551 : Int) * 987835436990161990925548123710463154281802531565917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH4)) = q11EdgeS001G030082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082E0LogY ^ 2) 3 2 q11EdgeS001G030082E0LogH4 q11EdgeS001G030082E0LogH3 q11EdgeS001G030082E0LogH4_exact hBridge32
theorem q11EdgeS001G030082E0LogH2_exact : hsum (q11EdgeS001G030082E0LogY ^ 2) 2 4 = q11EdgeS001G030082E0LogH2 := by
  have hBridge1 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hInt2 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306468431421 : Int) * (-306468431421 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1892554824131 * 1892554824131 := rfl
  have hBridge6 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0LogY ^ 2) = (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) := pow_two q11EdgeS001G030082E0LogY
  have hBridge8 : (q11EdgeS001G030082E0LogY ^ 2) = N3.frac (93922899457648180079241) (3581763762341520339905161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E0LogH2 = N3.frac (3605845493058877870285294753484408420406534606207213117044193508322522506592) (17690965856840812319090722421402450215406734115529398331020374179802999988185) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082E0LogH3 = N3.frac (144059270063785174744179096186157387129779623240551) (987835436990161990925548123710463154281802531565917) := rfl
  have hInt19 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (987835436990161990925548123710463154281802531565917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3538193171368162463818144484280490043081346823105879666204074835960599997637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93922899457648180079241 : Int) * (144059270063785174744179096186157387129779623240551 : Int) * (3538193171368162463818144484280490043081346823105879666204074835960599997637 : Int) = (13530464338143081293430053840783675465037556620266690168023734472384501791 : Int) * 3581763762341520339905161 * 987835436990161990925548123710463154281802531565917 := rfl
  have hBridge23 : ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH3) = N3.frac (13530464338143081293430053840783675465037556620266690168023734472384501791) (3538193171368162463818144484280490043081346823105879666204074835960599997637) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3538193171368162463818144484280490043081346823105879666204074835960599997637 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17690965856840812319090722421402450215406734115529398331020374179802999988185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3538193171368162463818144484280490043081346823105879666204074835960599997637 + (13530464338143081293430053840783675465037556620266690168023734472384501791 : Int) * 5) * (17690965856840812319090722421402450215406734115529398331020374179802999988185 : Int) = (3605845493058877870285294753484408420406534606207213117044193508322522506592 : Int) * 5 * 3538193171368162463818144484280490043081346823105879666204074835960599997637 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH3)) = N3.frac (3605845493058877870285294753484408420406534606207213117044193508322522506592) (17690965856840812319090722421402450215406734115529398331020374179802999988185) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17690965856840812319090722421402450215406734115529398331020374179802999988185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17690965856840812319090722421402450215406734115529398331020374179802999988185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3605845493058877870285294753484408420406534606207213117044193508322522506592 : Int) * 17690965856840812319090722421402450215406734115529398331020374179802999988185 = (3605845493058877870285294753484408420406534606207213117044193508322522506592 : Int) * 17690965856840812319090722421402450215406734115529398331020374179802999988185 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH3)) = q11EdgeS001G030082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082E0LogY ^ 2) 2 3 q11EdgeS001G030082E0LogH3 q11EdgeS001G030082E0LogH2 q11EdgeS001G030082E0LogH3_exact hBridge32
theorem q11EdgeS001G030082E0LogH1_exact : hsum (q11EdgeS001G030082E0LogY ^ 2) 1 5 = q11EdgeS001G030082E0LogH1 := by
  have hBridge1 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hInt2 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306468431421 : Int) * (-306468431421 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1892554824131 * 1892554824131 := rfl
  have hBridge6 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0LogY ^ 2) = (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) := pow_two q11EdgeS001G030082E0LogY
  have hBridge8 : (q11EdgeS001G030082E0LogY ^ 2) = N3.frac (93922899457648180079241) (3581763762341520339905161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E0LogH1 = N3.frac (64380874817966674484269611597207012880704350503333879327986693742231175347278911972572155892535092801) (190094581280560578119523607192725946836677032189343143455474890586365027355196084722349801401061568355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082E0LogH2 = N3.frac (3605845493058877870285294753484408420406534606207213117044193508322522506592) (17690965856840812319090722421402450215406734115529398331020374179802999988185) := rfl
  have hInt19 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17690965856840812319090722421402450215406734115529398331020374179802999988185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63364860426853526039841202397575315612225677396447714485158296862121675785065361574116600467020522785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93922899457648180079241 : Int) * (3605845493058877870285294753484408420406534606207213117044193508322522506592 : Int) * (63364860426853526039841202397575315612225677396447714485158296862121675785065361574116600467020522785 : Int) = (338671463704382814809469733210565756159557702295388280942798960036499854071183466151851808504856672 : Int) * 3581763762341520339905161 * 17690965856840812319090722421402450215406734115529398331020374179802999988185 := rfl
  have hBridge23 : ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH2) = N3.frac (338671463704382814809469733210565756159557702295388280942798960036499854071183466151851808504856672) (63364860426853526039841202397575315612225677396447714485158296862121675785065361574116600467020522785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63364860426853526039841202397575315612225677396447714485158296862121675785065361574116600467020522785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (190094581280560578119523607192725946836677032189343143455474890586365027355196084722349801401061568355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63364860426853526039841202397575315612225677396447714485158296862121675785065361574116600467020522785 + (338671463704382814809469733210565756159557702295388280942798960036499854071183466151851808504856672 : Int) * 3) * (190094581280560578119523607192725946836677032189343143455474890586365027355196084722349801401061568355 : Int) = (64380874817966674484269611597207012880704350503333879327986693742231175347278911972572155892535092801 : Int) * 3 * 63364860426853526039841202397575315612225677396447714485158296862121675785065361574116600467020522785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH2)) = N3.frac (64380874817966674484269611597207012880704350503333879327986693742231175347278911972572155892535092801) (190094581280560578119523607192725946836677032189343143455474890586365027355196084722349801401061568355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (190094581280560578119523607192725946836677032189343143455474890586365027355196084722349801401061568355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (190094581280560578119523607192725946836677032189343143455474890586365027355196084722349801401061568355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (64380874817966674484269611597207012880704350503333879327986693742231175347278911972572155892535092801 : Int) * 190094581280560578119523607192725946836677032189343143455474890586365027355196084722349801401061568355 = (64380874817966674484269611597207012880704350503333879327986693742231175347278911972572155892535092801 : Int) * 190094581280560578119523607192725946836677032189343143455474890586365027355196084722349801401061568355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH2)) = q11EdgeS001G030082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082E0LogY ^ 2) 1 4 q11EdgeS001G030082E0LogH2 q11EdgeS001G030082E0LogH1 q11EdgeS001G030082E0LogH2_exact hBridge32
theorem q11EdgeS001G030082E0LogH0_exact : hsum (q11EdgeS001G030082E0LogY ^ 2) 0 6 = q11EdgeS001G030082E0LogH0 := by
  have hBridge1 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hInt2 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306468431421 : Int) * (-306468431421 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1892554824131 * 1892554824131 := rfl
  have hBridge6 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0LogY ^ 2) = (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) := pow_two q11EdgeS001G030082E0LogY
  have hBridge8 : (q11EdgeS001G030082E0LogY ^ 2) = N3.frac (93922899457648180079241) (3581763762341520339905161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082E0LogH0 = N3.frac (228973573693573305770883293860326717085806607494426711129484211543885851833765562110243644296117945286960847663682229362474732) (226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082E0LogH1 = N3.frac (64380874817966674484269611597207012880704350503333879327986693742231175347278911972572155892535092801) (190094581280560578119523607192725946836677032189343143455474890586365027355196084722349801401061568355) := rfl
  have hInt19 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (190094581280560578119523607192725946836677032189343143455474890586365027355196084722349801401061568355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (93922899457648180079241 : Int) * (64380874817966674484269611597207012880704350503333879327986693742231175347278911972572155892535092801 : Int) * (226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385 : Int) = (2015612810841105848434605532880875527487594860616803715004469784907641367990749103266995983476137900539167036863041822881347 : Int) * 3581763762341520339905161 * 190094581280560578119523607192725946836677032189343143455474890586365027355196084722349801401061568355 := rfl
  have hBridge23 : ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH1) = N3.frac (2015612810841105848434605532880875527487594860616803715004469784907641367990749103266995983476137900539167036863041822881347) (226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385 + (2015612810841105848434605532880875527487594860616803715004469784907641367990749103266995983476137900539167036863041822881347 : Int) * 1) * (226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385 : Int) = (228973573693573305770883293860326717085806607494426711129484211543885851833765562110243644296117945286960847663682229362474732 : Int) * 1 * 226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH1)) = N3.frac (228973573693573305770883293860326717085806607494426711129484211543885851833765562110243644296117945286960847663682229362474732) (226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228973573693573305770883293860326717085806607494426711129484211543885851833765562110243644296117945286960847663682229362474732 : Int) * 226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385 = (228973573693573305770883293860326717085806607494426711129484211543885851833765562110243644296117945286960847663682229362474732 : Int) * 226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082E0LogY ^ 2) * q11EdgeS001G030082E0LogH1)) = q11EdgeS001G030082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082E0LogY ^ 2) 0 5 q11EdgeS001G030082E0LogH1 q11EdgeS001G030082E0LogH0 q11EdgeS001G030082E0LogH1_exact hBridge32
theorem q11EdgeS001G030082E0LogP0_exact : (q11EdgeS001G030082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082E0LogP0 := by
  have hBridge1 : q11EdgeS001G030082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082E0LogP1_exact : (q11EdgeS001G030082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082E0LogP1 := by
  have hBridge1 : q11EdgeS001G030082E0LogP1 = N3.frac (93922899457648180079241) (3581763762341520339905161) := rfl
  have hBridge2 : q11EdgeS001G030082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hInt4 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306468431421 : Int) * (-306468431421 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1892554824131 * 1892554824131 := rfl
  have hBridge8 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E0LogY ^ 2) = (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) := pow_two q11EdgeS001G030082E0LogY
  have hBridge10 : (q11EdgeS001G030082E0LogY ^ 2) = N3.frac (93922899457648180079241) (3581763762341520339905161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (93922899457648180079241 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1 * 3581763762341520339905161 := rfl
  have hBridge15 : (q11EdgeS001G030082E0LogP0 * (q11EdgeS001G030082E0LogY ^ 2)) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93922899457648180079241 : Int) * 3581763762341520339905161 = (93922899457648180079241 : Int) * 3581763762341520339905161 := rfl
  have hBridge19 : (q11EdgeS001G030082E0LogP0 * (q11EdgeS001G030082E0LogY ^ 2)) = q11EdgeS001G030082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E0LogY ^ 2) 0 q11EdgeS001G030082E0LogP0 q11EdgeS001G030082E0LogP1 q11EdgeS001G030082E0LogP0_exact hBridge19
theorem q11EdgeS001G030082E0LogP2_exact : (q11EdgeS001G030082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082E0LogP2 := by
  have hBridge1 : q11EdgeS001G030082E0LogP2 = N3.frac (8821511042531488799674585609159398869039136081) (12829031649222882999033092515720300704958474435921) := rfl
  have hBridge2 : q11EdgeS001G030082E0LogP1 = N3.frac (93922899457648180079241) (3581763762341520339905161) := rfl
  have hBridge3 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hInt4 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306468431421 : Int) * (-306468431421 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1892554824131 * 1892554824131 := rfl
  have hBridge8 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E0LogY ^ 2) = (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) := pow_two q11EdgeS001G030082E0LogY
  have hBridge10 : (q11EdgeS001G030082E0LogY ^ 2) = N3.frac (93922899457648180079241) (3581763762341520339905161) := hBridge9.trans hBridge8
  have hInt11 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12829031649222882999033092515720300704958474435921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93922899457648180079241 : Int) * (93922899457648180079241 : Int) * (12829031649222882999033092515720300704958474435921 : Int) = (8821511042531488799674585609159398869039136081 : Int) * 3581763762341520339905161 * 3581763762341520339905161 := rfl
  have hBridge15 : (q11EdgeS001G030082E0LogP1 * (q11EdgeS001G030082E0LogY ^ 2)) = N3.frac (8821511042531488799674585609159398869039136081) (12829031649222882999033092515720300704958474435921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12829031649222882999033092515720300704958474435921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12829031649222882999033092515720300704958474435921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8821511042531488799674585609159398869039136081 : Int) * 12829031649222882999033092515720300704958474435921 = (8821511042531488799674585609159398869039136081 : Int) * 12829031649222882999033092515720300704958474435921 := rfl
  have hBridge19 : (q11EdgeS001G030082E0LogP1 * (q11EdgeS001G030082E0LogY ^ 2)) = q11EdgeS001G030082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E0LogY ^ 2) 1 q11EdgeS001G030082E0LogP1 q11EdgeS001G030082E0LogP2 q11EdgeS001G030082E0LogP1_exact hBridge19
theorem q11EdgeS001G030082E0LogP3_exact : (q11EdgeS001G030082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082E0LogP3 := by
  have hBridge1 : q11EdgeS001G030082E0LogP3 = N3.frac (828541894712218201014931135418628095138481065748237721023512762194521) (45950560667118993036599279016629740819238270429946489171481491376111688281) := rfl
  have hBridge2 : q11EdgeS001G030082E0LogP2 = N3.frac (8821511042531488799674585609159398869039136081) (12829031649222882999033092515720300704958474435921) := rfl
  have hBridge3 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hInt4 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306468431421 : Int) * (-306468431421 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1892554824131 * 1892554824131 := rfl
  have hBridge8 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E0LogY ^ 2) = (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) := pow_two q11EdgeS001G030082E0LogY
  have hBridge10 : (q11EdgeS001G030082E0LogY ^ 2) = N3.frac (93922899457648180079241) (3581763762341520339905161) := hBridge9.trans hBridge8
  have hInt11 : (12829031649222882999033092515720300704958474435921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45950560667118993036599279016629740819238270429946489171481491376111688281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8821511042531488799674585609159398869039136081 : Int) * (93922899457648180079241 : Int) * (45950560667118993036599279016629740819238270429946489171481491376111688281 : Int) = (828541894712218201014931135418628095138481065748237721023512762194521 : Int) * 12829031649222882999033092515720300704958474435921 * 3581763762341520339905161 := rfl
  have hBridge15 : (q11EdgeS001G030082E0LogP2 * (q11EdgeS001G030082E0LogY ^ 2)) = N3.frac (828541894712218201014931135418628095138481065748237721023512762194521) (45950560667118993036599279016629740819238270429946489171481491376111688281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45950560667118993036599279016629740819238270429946489171481491376111688281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45950560667118993036599279016629740819238270429946489171481491376111688281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (828541894712218201014931135418628095138481065748237721023512762194521 : Int) * 45950560667118993036599279016629740819238270429946489171481491376111688281 = (828541894712218201014931135418628095138481065748237721023512762194521 : Int) * 45950560667118993036599279016629740819238270429946489171481491376111688281 := rfl
  have hBridge19 : (q11EdgeS001G030082E0LogP2 * (q11EdgeS001G030082E0LogY ^ 2)) = q11EdgeS001G030082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E0LogY ^ 2) 2 q11EdgeS001G030082E0LogP2 q11EdgeS001G030082E0LogP3 q11EdgeS001G030082E0LogP2_exact hBridge19
theorem q11EdgeS001G030082E0LogP4_exact : (q11EdgeS001G030082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082E0LogP4 := by
  have hBridge1 : q11EdgeS001G030082E0LogP4 = N3.frac (77819057073504994394339846260127398714546792090384307490691275153521472313098516410836038561) (164584053056762405298288837396299521070716045185578479182229342499017339701468471621082079135118241) := rfl
  have hBridge2 : q11EdgeS001G030082E0LogP3 = N3.frac (828541894712218201014931135418628095138481065748237721023512762194521) (45950560667118993036599279016629740819238270429946489171481491376111688281) := rfl
  have hBridge3 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hInt4 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306468431421 : Int) * (-306468431421 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1892554824131 * 1892554824131 := rfl
  have hBridge8 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E0LogY ^ 2) = (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) := pow_two q11EdgeS001G030082E0LogY
  have hBridge10 : (q11EdgeS001G030082E0LogY ^ 2) = N3.frac (93922899457648180079241) (3581763762341520339905161) := hBridge9.trans hBridge8
  have hInt11 : (45950560667118993036599279016629740819238270429946489171481491376111688281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164584053056762405298288837396299521070716045185578479182229342499017339701468471621082079135118241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (828541894712218201014931135418628095138481065748237721023512762194521 : Int) * (93922899457648180079241 : Int) * (164584053056762405298288837396299521070716045185578479182229342499017339701468471621082079135118241 : Int) = (77819057073504994394339846260127398714546792090384307490691275153521472313098516410836038561 : Int) * 45950560667118993036599279016629740819238270429946489171481491376111688281 * 3581763762341520339905161 := rfl
  have hBridge15 : (q11EdgeS001G030082E0LogP3 * (q11EdgeS001G030082E0LogY ^ 2)) = N3.frac (77819057073504994394339846260127398714546792090384307490691275153521472313098516410836038561) (164584053056762405298288837396299521070716045185578479182229342499017339701468471621082079135118241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164584053056762405298288837396299521070716045185578479182229342499017339701468471621082079135118241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164584053056762405298288837396299521070716045185578479182229342499017339701468471621082079135118241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (77819057073504994394339846260127398714546792090384307490691275153521472313098516410836038561 : Int) * 164584053056762405298288837396299521070716045185578479182229342499017339701468471621082079135118241 = (77819057073504994394339846260127398714546792090384307490691275153521472313098516410836038561 : Int) * 164584053056762405298288837396299521070716045185578479182229342499017339701468471621082079135118241 := rfl
  have hBridge19 : (q11EdgeS001G030082E0LogP3 * (q11EdgeS001G030082E0LogY ^ 2)) = q11EdgeS001G030082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E0LogY ^ 2) 3 q11EdgeS001G030082E0LogP3 q11EdgeS001G030082E0LogP4 q11EdgeS001G030082E0LogP3_exact hBridge19
theorem q11EdgeS001G030082E0LogP5_exact : (q11EdgeS001G030082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082E0LogP5 := by
  have hBridge1 : q11EdgeS001G030082E0LogP5 = N3.frac (7308991473403795009667294359006915599828102531624598310175316252134778664152638063354916939006393203762527511612201) (589501197098005714084282307344015172878750682165740019258388939633709637573441072745393891721147551653043326303426461141801) := rfl
  have hBridge2 : q11EdgeS001G030082E0LogP4 = N3.frac (77819057073504994394339846260127398714546792090384307490691275153521472313098516410836038561) (164584053056762405298288837396299521070716045185578479182229342499017339701468471621082079135118241) := rfl
  have hBridge3 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hInt4 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306468431421 : Int) * (-306468431421 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1892554824131 * 1892554824131 := rfl
  have hBridge8 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E0LogY ^ 2) = (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) := pow_two q11EdgeS001G030082E0LogY
  have hBridge10 : (q11EdgeS001G030082E0LogY ^ 2) = N3.frac (93922899457648180079241) (3581763762341520339905161) := hBridge9.trans hBridge8
  have hInt11 : (164584053056762405298288837396299521070716045185578479182229342499017339701468471621082079135118241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (589501197098005714084282307344015172878750682165740019258388939633709637573441072745393891721147551653043326303426461141801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (77819057073504994394339846260127398714546792090384307490691275153521472313098516410836038561 : Int) * (93922899457648180079241 : Int) * (589501197098005714084282307344015172878750682165740019258388939633709637573441072745393891721147551653043326303426461141801 : Int) = (7308991473403795009667294359006915599828102531624598310175316252134778664152638063354916939006393203762527511612201 : Int) * 164584053056762405298288837396299521070716045185578479182229342499017339701468471621082079135118241 * 3581763762341520339905161 := rfl
  have hBridge15 : (q11EdgeS001G030082E0LogP4 * (q11EdgeS001G030082E0LogY ^ 2)) = N3.frac (7308991473403795009667294359006915599828102531624598310175316252134778664152638063354916939006393203762527511612201) (589501197098005714084282307344015172878750682165740019258388939633709637573441072745393891721147551653043326303426461141801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (589501197098005714084282307344015172878750682165740019258388939633709637573441072745393891721147551653043326303426461141801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (589501197098005714084282307344015172878750682165740019258388939633709637573441072745393891721147551653043326303426461141801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7308991473403795009667294359006915599828102531624598310175316252134778664152638063354916939006393203762527511612201 : Int) * 589501197098005714084282307344015172878750682165740019258388939633709637573441072745393891721147551653043326303426461141801 = (7308991473403795009667294359006915599828102531624598310175316252134778664152638063354916939006393203762527511612201 : Int) * 589501197098005714084282307344015172878750682165740019258388939633709637573441072745393891721147551653043326303426461141801 := rfl
  have hBridge19 : (q11EdgeS001G030082E0LogP4 * (q11EdgeS001G030082E0LogY ^ 2)) = q11EdgeS001G030082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E0LogY ^ 2) 4 q11EdgeS001G030082E0LogP4 q11EdgeS001G030082E0LogP5 q11EdgeS001G030082E0LogP4_exact hBridge19
theorem q11EdgeS001G030082E0LogP6_exact : (q11EdgeS001G030082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082E0LogP6 := by
  have hBridge1 : q11EdgeS001G030082E0LogP6 = N3.frac (686481671293312470927622296295586063469006895416427888499535433233587109271067950895737512834908253197028122687969553439298095991842419441) (2111454025622583078383425602986969132137347722274537935660707250264441654320202490241294675599102187002322868903327321132258137366216003584112734961) := rfl
  have hBridge2 : q11EdgeS001G030082E0LogP5 = N3.frac (7308991473403795009667294359006915599828102531624598310175316252134778664152638063354916939006393203762527511612201) (589501197098005714084282307344015172878750682165740019258388939633709637573441072745393891721147551653043326303426461141801) := rfl
  have hBridge3 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hInt4 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306468431421 : Int) * (-306468431421 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1892554824131 * 1892554824131 := rfl
  have hBridge8 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E0LogY ^ 2) = (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) := pow_two q11EdgeS001G030082E0LogY
  have hBridge10 : (q11EdgeS001G030082E0LogY ^ 2) = N3.frac (93922899457648180079241) (3581763762341520339905161) := hBridge9.trans hBridge8
  have hInt11 : (589501197098005714084282307344015172878750682165740019258388939633709637573441072745393891721147551653043326303426461141801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2111454025622583078383425602986969132137347722274537935660707250264441654320202490241294675599102187002322868903327321132258137366216003584112734961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7308991473403795009667294359006915599828102531624598310175316252134778664152638063354916939006393203762527511612201 : Int) * (93922899457648180079241 : Int) * (2111454025622583078383425602986969132137347722274537935660707250264441654320202490241294675599102187002322868903327321132258137366216003584112734961 : Int) = (686481671293312470927622296295586063469006895416427888499535433233587109271067950895737512834908253197028122687969553439298095991842419441 : Int) * 589501197098005714084282307344015172878750682165740019258388939633709637573441072745393891721147551653043326303426461141801 * 3581763762341520339905161 := rfl
  have hBridge15 : (q11EdgeS001G030082E0LogP5 * (q11EdgeS001G030082E0LogY ^ 2)) = N3.frac (686481671293312470927622296295586063469006895416427888499535433233587109271067950895737512834908253197028122687969553439298095991842419441) (2111454025622583078383425602986969132137347722274537935660707250264441654320202490241294675599102187002322868903327321132258137366216003584112734961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2111454025622583078383425602986969132137347722274537935660707250264441654320202490241294675599102187002322868903327321132258137366216003584112734961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2111454025622583078383425602986969132137347722274537935660707250264441654320202490241294675599102187002322868903327321132258137366216003584112734961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (686481671293312470927622296295586063469006895416427888499535433233587109271067950895737512834908253197028122687969553439298095991842419441 : Int) * 2111454025622583078383425602986969132137347722274537935660707250264441654320202490241294675599102187002322868903327321132258137366216003584112734961 = (686481671293312470927622296295586063469006895416427888499535433233587109271067950895737512834908253197028122687969553439298095991842419441 : Int) * 2111454025622583078383425602986969132137347722274537935660707250264441654320202490241294675599102187002322868903327321132258137366216003584112734961 := rfl
  have hBridge19 : (q11EdgeS001G030082E0LogP5 * (q11EdgeS001G030082E0LogY ^ 2)) = q11EdgeS001G030082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E0LogY ^ 2) 5 q11EdgeS001G030082E0LogP5 q11EdgeS001G030082E0LogP6 q11EdgeS001G030082E0LogP5_exact hBridge19
def q11EdgeS001G030082E0LogPositive : QI := ⟨((1927111664243 : Rat) / 1099511627776), ((1927111664483 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082E0LogPositive_exact : logPos q11EdgeS001G030082E0LogArgument q11EdgeS001G030082E0LogK = q11EdgeS001G030082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082E0LogArgument q11EdgeS001G030082E0LogK q11EdgeS001G030082E0LogDown q11EdgeS001G030082E0LogUp q11EdgeS001G030082E0LogY q11EdgeS001G030082E0LogH0 q11EdgeS001G030082E0LogP6 q11EdgeS001G030082E0LogPositive
    q11EdgeS001G030082E0LogDown_exact q11EdgeS001G030082E0LogUp_exact q11EdgeS001G030082E0LogY_exact q11EdgeS001G030082E0LogH0_exact q11EdgeS001G030082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082E0LogDown = N3.frac (793043196355) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G030082E0LogUp = N3.frac (198260799089) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G030082E0LogY = N3.frac (-306468431421) (1892554824131) := rfl
  have hBridge7 : q11EdgeS001G030082E0LogH0 = N3.frac (228973573693573305770883293860326717085806607494426711129484211543885851833765562110243644296117945286960847663682229362474732) (226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385) := rfl
  have hBridge8 : q11EdgeS001G030082E0LogP6 = N3.frac (686481671293312470927622296295586063469006895416427888499535433233587109271067950895737512834908253197028122687969553439298095991842419441) (2111454025622583078383425602986969132137347722274537935660707250264441654320202490241294675599102187002322868903327321132258137366216003584112734961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (793043196355 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 793043196354 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1892554824131 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892554824130 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-306468431421 : Int) * 1 < (0 : Int) * 1892554824131 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306468431420 rfl
  have hBridge16 : q11EdgeS001G030082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G030082E0LogY) = N3.frac (306468431421) (1892554824131) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-306468431421) (1892554824131))
  have hInt18 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429530383743549616139000609176420897210831729935173676431296100587525303698315554825068101923355653682207260536095237315931465347925973435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-306468431421 : Int) * (228973573693573305770883293860326717085806607494426711129484211543885851833765562110243644296117945286960847663682229362474732 : Int) * (429530383743549616139000609176420897210831729935173676431296100587525303698315554825068101923355653682207260536095237315931465347925973435 : Int) = (-70173171966730160328080210283028128847865591261374377159496909536639637714568548263774720343565940331704390707729225381709979954787354172 : Int) * 1892554824131 * 226957960882732199922448688327445841558319012633809907414479741758978210465774813006976648312641807386421680626819187539593385 := rfl
  have hBridge22 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogH0) = N3.frac (-70173171966730160328080210283028128847865591261374377159496909536639637714568548263774720343565940331704390707729225381709979954787354172) (429530383743549616139000609176420897210831729935173676431296100587525303698315554825068101923355653682207260536095237315931465347925973435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (429530383743549616139000609176420897210831729935173676431296100587525303698315554825068101923355653682207260536095237315931465347925973435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (429530383743549616139000609176420897210831729935173676431296100587525303698315554825068101923355653682207260536095237315931465347925973435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-70173171966730160328080210283028128847865591261374377159496909536639637714568548263774720343565940331704390707729225381709979954787354172 : Int) * (429530383743549616139000609176420897210831729935173676431296100587525303698315554825068101923355653682207260536095237315931465347925973435 : Int) = (-140346343933460320656160420566056257695731182522748754318993819073279275429137096527549440687131880663408781415458450763419959909574708344 : Int) * 1 * 429530383743549616139000609176420897210831729935173676431296100587525303698315554825068101923355653682207260536095237315931465347925973435 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogH0)) = N3.frac (-140346343933460320656160420566056257695731182522748754318993819073279275429137096527549440687131880663408781415458450763419959909574708344) (429530383743549616139000609176420897210831729935173676431296100587525303698315554825068101923355653682207260536095237315931465347925973435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2111454025622583078383425602986969132137347722274537935660707250264441654320202490241294675599102187002322868903327321132258137366216003584112734961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3996042502122839685691880629846325994156923818666081574123637603311296978334881520278921688532205536583678631245816007086188158954012568204088142779792770143891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306468431421 : Int) * (686481671293312470927622296295586063469006895416427888499535433233587109271067950895737512834908253197028122687969553439298095991842419441 : Int) * (3996042502122839685691880629846325994156923818666081574123637603311296978334881520278921688532205536583678631245816007086188158954012568204088142779792770143891 : Int) = (210384961000527997372406069966854359837254693086905649583411709510307115271469921608521327473462187289740317219006371269947523217851833497892825655661 : Int) * 1892554824131 * 2111454025622583078383425602986969132137347722274537935660707250264441654320202490241294675599102187002322868903327321132258137366216003584112734961 := rfl
  have hBridge32 : ((-q11EdgeS001G030082E0LogY) * q11EdgeS001G030082E0LogP6) = N3.frac (210384961000527997372406069966854359837254693086905649583411709510307115271469921608521327473462187289740317219006371269947523217851833497892825655661) (3996042502122839685691880629846325994156923818666081574123637603311296978334881520278921688532205536583678631245816007086188158954012568204088142779792770143891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1892554824131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-306468431421 : Int) * (-306468431421 : Int) * (3581763762341520339905161 : Int) = (93922899457648180079241 : Int) * 1892554824131 * 1892554824131 := rfl
  have hBridge37 : (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) = N3.frac (93922899457648180079241) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G030082E0LogY ^ 2) = (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogY) := pow_two q11EdgeS001G030082E0LogY
  have hBridge39 : (q11EdgeS001G030082E0LogY ^ 2) = N3.frac (93922899457648180079241) (3581763762341520339905161) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3581763762341520339905161 - (93922899457648180079241 : Int) * 1) * (3581763762341520339905161 : Int) = (3487840862883872159825920 : Int) * 1 * 3581763762341520339905161 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G030082E0LogY ^ 2)) = N3.frac (3487840862883872159825920) (3581763762341520339905161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3996042502122839685691880629846325994156923818666081574123637603311296978334881520278921688532205536583678631245816007086188158954012568204088142779792770143891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3581763762341520339905161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3891256166937513839179969954831909568049980441858420328497968584586464166573137523982554651319712297874472484510025265919001516597544791882593852317737964011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3487840862883872159825920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (210384961000527997372406069966854359837254693086905649583411709510307115271469921608521327473462187289740317219006371269947523217851833497892825655661 : Int) * 3581763762341520339905161 * (3891256166937513839179969954831909568049980441858420328497968584586464166573137523982554651319712297874472484510025265919001516597544791882593852317737964011520 : Int) = (210384961000527997372406069966854359837254693086905649583411709510307115271469921608521327473462187289740317219006371269947523217851833497892825655661 : Int) * 3996042502122839685691880629846325994156923818666081574123637603311296978334881520278921688532205536583678631245816007086188158954012568204088142779792770143891 * (3487840862883872159825920 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G030082E0LogY) * q11EdgeS001G030082E0LogP6) / ((1 : Rat) - (q11EdgeS001G030082E0LogY ^ 2))) = N3.frac (210384961000527997372406069966854359837254693086905649583411709510307115271469921608521327473462187289740317219006371269947523217851833497892825655661) (3891256166937513839179969954831909568049980441858420328497968584586464166573137523982554651319712297874472484510025265919001516597544791882593852317737964011520) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3891256166937513839179969954831909568049980441858420328497968584586464166573137523982554651319712297874472484510025265919001516597544791882593852317737964011520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1945628083468756919589984977415954784024990220929210164248984292293232083286568761991277325659856148937236242255012632959500758298772395941296926158868982005760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (210384961000527997372406069966854359837254693086905649583411709510307115271469921608521327473462187289740317219006371269947523217851833497892825655661 : Int) * (1945628083468756919589984977415954784024990220929210164248984292293232083286568761991277325659856148937236242255012632959500758298772395941296926158868982005760 : Int) = (210384961000527997372406069966854359837254693086905649583411709510307115271469921608521327473462187289740317219006371269947523217851833497892825655661 : Int) * 1 * 3891256166937513839179969954831909568049980441858420328497968584586464166573137523982554651319712297874472484510025265919001516597544791882593852317737964011520 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G030082E0LogY) * q11EdgeS001G030082E0LogP6) / ((1 : Rat) - (q11EdgeS001G030082E0LogY ^ 2)))) = N3.frac (210384961000527997372406069966854359837254693086905649583411709510307115271469921608521327473462187289740317219006371269947523217851833497892825655661) (1945628083468756919589984977415954784024990220929210164248984292293232083286568761991277325659856148937236242255012632959500758298772395941296926158868982005760) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G030082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G030082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G030082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G030082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((198260799089 : Int) * 1099511627776 - (793043196355 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G030082E0LogUp - q11EdgeS001G030082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (793043196355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (793043196355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (793043196355 : Int) = (1 : Int) * 1099511627776 * (793043196355 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G030082E0LogUp - q11EdgeS001G030082E0LogDown) / q11EdgeS001G030082E0LogDown) = N3.frac (1) (793043196355) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (429530383743549616139000609176420897210831729935173676431296100587525303698315554825068101923355653682207260536095237315931465347925973435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1945628083468756919589984977415954784024990220929210164248984292293232083286568761991277325659856148937236242255012632959500758298772395941296926158868982005760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (29962672485418856561685768652205703673984849402309836529434358101315774082613158934665670815161784693633438130727194547576311677801094897495972662846582322888704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-140346343933460320656160420566056257695731182522748754318993819073279275429137096527549440687131880663408781415458450763419959909574708344 : Int) * 1945628083468756919589984977415954784024990220929210164248984292293232083286568761991277325659856148937236242255012632959500758298772395941296926158868982005760 - (210384961000527997372406069966854359837254693086905649583411709510307115271469921608521327473462187289740317219006371269947523217851833497892825655661 : Int) * 429530383743549616139000609176420897210831729935173676431296100587525303698315554825068101923355653682207260536095237315931465347925973435) * (29962672485418856561685768652205703673984849402309836529434358101315774082613158934665670815161784693633438130727194547576311677801094897495972662846582322888704 : Int) = (-9790114269789467230934490063897304305377103992080258665727325628642474764830630737207339275392295819974440663511513242025381090291814550503490396914000271326709 : Int) * 429530383743549616139000609176420897210831729935173676431296100587525303698315554825068101923355653682207260536095237315931465347925973435 * 1945628083468756919589984977415954784024990220929210164248984292293232083286568761991277325659856148937236242255012632959500758298772395941296926158868982005760 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082E0LogY) * q11EdgeS001G030082E0LogP6) / ((1 : Rat) - (q11EdgeS001G030082E0LogY ^ 2))))) = N3.frac (-9790114269789467230934490063897304305377103992080258665727325628642474764830630737207339275392295819974440663511513242025381090291814550503490396914000271326709) (29962672485418856561685768652205703673984849402309836529434358101315774082613158934665670815161784693633438130727194547576311677801094897495972662846582322888704) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G030082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (29962672485418856561685768652205703673984849402309836529434358101315774082613158934665670815161784693633438130727194547576311677801094897495972662846582322888704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (14287315600118091851084598852255679928772377682833593620984248209627043763453082530339084060269253107849806847919080041683345641041324089763628322051325952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-9790114269789467230934490063897304305377103992080258665727325628642474764830630737207339275392295819974440663511513242025381090291814550503490396914000271326709 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 29962672485418856561685768652205703673984849402309836529434358101315774082613158934665670815161784693633438130727194547576311677801094897495972662846582322888704) * (14287315600118091851084598852255679928772377682833593620984248209627043763453082530339084060269253107849806847919080041683345641041324089763628322051325952000000000000000000000 : Int) = (25041347311085663390236259399970762235876090333705886812223195123862985489323944550844996656600133175198555256897971963943959651466273091492448148056452079555875668877026504327 : Int) * 29962672485418856561685768652205703673984849402309836529434358101315774082613158934665670815161784693633438130727194547576311677801094897495972662846582322888704 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082E0LogY) * q11EdgeS001G030082E0LogP6) / ((1 : Rat) - (q11EdgeS001G030082E0LogY ^ 2))))) + ((q11EdgeS001G030082E0LogK : Rat) * L2.lo)) = N3.frac (25041347311085663390236259399970762235876090333705886812223195123862985489323944550844996656600133175198555256897971963943959651466273091492448148056452079555875668877026504327) (14287315600118091851084598852255679928772377682833593620984248209627043763453082530339084060269253107849806847919080041683345641041324089763628322051325952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (429530383743549616139000609176420897210831729935173676431296100587525303698315554825068101923355653682207260536095237315931465347925973435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1945628083468756919589984977415954784024990220929210164248984292293232083286568761991277325659856148937236242255012632959500758298772395941296926158868982005760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (149813362427094282808428843261028518369924247011549182647171790506578870413065794673328354075808923468167190653635972737881558389005474487479863314232911614443520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-140346343933460320656160420566056257695731182522748754318993819073279275429137096527549440687131880663408781415458450763419959909574708344 : Int) * 1945628083468756919589984977415954784024990220929210164248984292293232083286568761991277325659856148937236242255012632959500758298772395941296926158868982005760 + (210384961000527997372406069966854359837254693086905649583411709510307115271469921608521327473462187289740317219006371269947523217851833497892825655661 : Int) * 429530383743549616139000609176420897210831729935173676431296100587525303698315554825068101923355653682207260536095237315931465347925973435) * (149813362427094282808428843261028518369924247011549182647171790506578870413065794673328354075808923468167190653635972737881558389005474487479863314232911614443520 : Int) = (-48950571316548052160591138724135986751989948545464070593253158107366970559565857934230328449249194668959026474937557358399924275887154176968269625894506205661751 : Int) * 429530383743549616139000609176420897210831729935173676431296100587525303698315554825068101923355653682207260536095237315931465347925973435 * 1945628083468756919589984977415954784024990220929210164248984292293232083286568761991277325659856148937236242255012632959500758298772395941296926158868982005760 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082E0LogY) * q11EdgeS001G030082E0LogP6) / ((1 : Rat) - (q11EdgeS001G030082E0LogY ^ 2))))) = N3.frac (-48950571316548052160591138724135986751989948545464070593253158107366970559565857934230328449249194668959026474937557358399924275887154176968269625894506205661751) (149813362427094282808428843261028518369924247011549182647171790506578870413065794673328354075808923468167190653635972737881558389005474487479863314232911614443520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (149813362427094282808428843261028518369924247011549182647171790506578870413065794673328354075808923468167190653635972737881558389005474487479863314232911614443520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (793043196355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (149813362427094282808428843261028518369924247011549182647171790506578870413065794673328354075808923468167190653635972737881558389005474487479863314232911614443520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-48950571316548052160591138724135986751989948545464070593253158107366970559565857934230328449249194668959026474937557358399924275887154176968269625894506205661751 : Int) * 793043196355 + (1 : Int) * 149813362427094282808428843261028518369924247011549182647171790506578870413065794673328354075808923468167190653635972737881558389005474487479863314232911614443520) * (149813362427094282808428843261028518369924247011549182647171790506578870413065794673328354075808923468167190653635972737881558389005474487479863314232911614443520 : Int) = (-48950571316359142700027490657343501743960579688084077003797216972994874278691285383578758973843190189088705094468638865103665155573473847911327615799679732009527 : Int) * 149813362427094282808428843261028518369924247011549182647171790506578870413065794673328354075808923468167190653635972737881558389005474487479863314232911614443520 * 793043196355 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082E0LogY) * q11EdgeS001G030082E0LogP6) / ((1 : Rat) - (q11EdgeS001G030082E0LogY ^ 2))))) + ((q11EdgeS001G030082E0LogUp - q11EdgeS001G030082E0LogDown) / q11EdgeS001G030082E0LogDown)) = N3.frac (-48950571316359142700027490657343501743960579688084077003797216972994874278691285383578758973843190189088705094468638865103665155573473847911327615799679732009527) (149813362427094282808428843261028518369924247011549182647171790506578870413065794673328354075808923468167190653635972737881558389005474487479863314232911614443520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G030082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (149813362427094282808428843261028518369924247011549182647171790506578870413065794673328354075808923468167190653635972737881558389005474487479863314232911614443520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (14287315600118091851084598852255679928772377682833593620984248209627043763453082530339084060269253107849806847919080041683345641041324089763628322051325952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-48950571316359142700027490657343501743960579688084077003797216972994874278691285383578758973843190189088705094468638865103665155573473847911327615799679732009527 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 149813362427094282808428843261028518369924247011549182647171790506578870413065794673328354075808923468167190653635972737881558389005474487479863314232911614443520) * (14287315600118091851084598852255679928772377682833593620984248209627043763453082530339084060269253107849806847919080041683345641041324089763628322051325952000000000000000000000 : Int) = (25041347314193515701856437598730251546269445398298277051933925095868080694001849030251131644846811174199436765278514157874370214729833083597910131158996677952792782175700013433 : Int) * 149813362427094282808428843261028518369924247011549182647171790506578870413065794673328354075808923468167190653635972737881558389005474487479863314232911614443520 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082E0LogY) * q11EdgeS001G030082E0LogP6) / ((1 : Rat) - (q11EdgeS001G030082E0LogY ^ 2))))) + ((q11EdgeS001G030082E0LogUp - q11EdgeS001G030082E0LogDown) / q11EdgeS001G030082E0LogDown)) + ((q11EdgeS001G030082E0LogK : Rat) * L2.hi)) = N3.frac (25041347314193515701856437598730251546269445398298277051933925095868080694001849030251131644846811174199436765278514157874370214729833083597910131158996677952792782175700013433) (14287315600118091851084598852255679928772377682833593620984248209627043763453082530339084060269253107849806847919080041683345641041324089763628322051325952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (14287315600118091851084598852255679928772377682833593620984248209627043763453082530339084060269253107849806847919080041683345641041324089763628322051325952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1927111664243 : Int) * 14287315600118091851084598852255679928772377682833593620984248209627043763453082530339084060269253107849806847919080041683345641041324089763628322051325952000000000000000000000 ≤ (25041347311085663390236259399970762235876090333705886812223195123862985489323944550844996656600133175198555256897971963943959651466273091492448148056452079555875668877026504327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7406129498302459322742810689520891958180032377833789119691675233374247382565647669936050049901640535934665907316627703201801830296544282405945708244773496052193743274877386752 rfl
  have hInt115 : (25041347311085663390236259399970762235876090333705886812223195123862985489323944550844996656600133175198555256897971963943959651466273091492448148056452079555875668877026504327 : Int) * 1099511627776 < ((1927111664243 : Int)+1) * 14287315600118091851084598852255679928772377682833593620984248209627043763453082530339084060269253107849806847919080041683345641041324089763628322051325952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6881186101815632528341788162734787970592345304999804501292572976252796380887434860403034010367612571915140940602452338481543810744779807357682613806552455947806256725122613247 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082E0LogY) * q11EdgeS001G030082E0LogP6) / ((1 : Rat) - (q11EdgeS001G030082E0LogY ^ 2))))) + ((q11EdgeS001G030082E0LogK : Rat) * L2.lo))) = N3.frac (1927111664243) 1099511627776 := root129_rdn_cert (1927111664243 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (14287315600118091851084598852255679928772377682833593620984248209627043763453082530339084060269253107849806847919080041683345641041324089763628322051325952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1927111664483 : Int)-1) * 14287315600118091851084598852255679928772377682833593620984248209627043763453082530339084060269253107849806847919080041683345641041324089763628322051325952000000000000000000000 < (25041347314193515701856437598730251546269445398298277051933925095868080694001849030251131644846811174199436765278514157874370214729833083597910131158996677952792782175700013433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9857455106985038078757440597482930905494380587564460596969492193765431849760273646786514551535876698218962548532483422784067445926301330462594849008406351227720601982895915007 rfl
  have hInt119 : (25041347314193515701856437598730251546269445398298277051933925095868080694001849030251131644846811174199436765278514157874370214729833083597910131158996677952792782175700013433 : Int) * 1099511627776 ≤ (1927111664483 : Int) * 14287315600118091851084598852255679928772377682833593620984248209627043763453082530339084060269253107849806847919080041683345641041324089763628322051325952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4429860493133053772327158254772749023277997095269133024014756015861611913692808883552569508733376409630844299386596618899278195115022759301033473042919600772279398017104084992 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082E0LogY) * q11EdgeS001G030082E0LogP6) / ((1 : Rat) - (q11EdgeS001G030082E0LogY ^ 2))))) + ((q11EdgeS001G030082E0LogUp - q11EdgeS001G030082E0LogDown) / q11EdgeS001G030082E0LogDown)) + ((q11EdgeS001G030082E0LogK : Rat) * L2.hi))) = N3.frac (1927111664483) 1099511627776 := root129_rup_cert (1927111664483 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G030082E0LogPositive.lo = N3.frac (1927111664243) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G030082E0LogPositive.hi = N3.frac (1927111664483) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1927111664243 : Int) * 1099511627776 = (1927111664243 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082E0LogY) * q11EdgeS001G030082E0LogP6) / ((1 : Rat) - (q11EdgeS001G030082E0LogY ^ 2))))) + ((q11EdgeS001G030082E0LogK : Rat) * L2.lo))) = q11EdgeS001G030082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1927111664483 : Int) * 1099511627776 = (1927111664483 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G030082E0LogY * q11EdgeS001G030082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082E0LogY) * q11EdgeS001G030082E0LogP6) / ((1 : Rat) - (q11EdgeS001G030082E0LogY ^ 2))))) + ((q11EdgeS001G030082E0LogUp - q11EdgeS001G030082E0LogDown) / q11EdgeS001G030082E0LogDown)) + ((q11EdgeS001G030082E0LogK : Rat) * L2.hi))) = q11EdgeS001G030082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G030082E0LogValue : QI := ⟨((1927111664243 : Rat) / 1099511627776), ((1927111664483 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G030082E0LogValue_exact : logI q11EdgeS001G030082E0LogArgument = q11EdgeS001G030082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082E0LogArgument q11EdgeS001G030082E0LogK q11EdgeS001G030082E0LogPositive q11EdgeS001G030082E0LogValue q11EdgeS001G030082E0LogK_exact q11EdgeS001G030082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082E0LogArgument = N3.frac (232160256682712948281719390852386618932721) (40234709613440722488007594507218025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt7 : (0 : Int) * 40234709613440722488007594507218025000000 < (232160256682712948281719390852386618932721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 232160256682712948281719390852386618932720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082E0LogPositive.lo = N3.frac (1927111664243) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G030082E0LogPositive.hi = N3.frac (1927111664483) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G030082E0LogValue.lo = N3.frac (1927111664243) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G030082E0LogValue.hi = N3.frac (1927111664483) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1927111664243 : Int) * 1099511627776 = (1927111664243 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G030082E0LogPositive.lo = q11EdgeS001G030082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1927111664483 : Int) * 1099511627776 = (1927111664483 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G030082E0LogPositive.hi = q11EdgeS001G030082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082E0AtanMagnitude : Rat := ((481191995448294169561 : Rat) / 24789517930000000000)
def q11EdgeS001G030082E0AtanReduced : Rat := ((24789517930000000000 : Rat) / 481191995448294169561)
def q11EdgeS001G030082E0AtanRatio : Rat := ((24789517930000000000 : Rat) / 481191995448294169561)
def q11EdgeS001G030082E0AtanDown : Rat := ((14160856513 : Rat) / 274877906944)
def q11EdgeS001G030082E0AtanUp : Rat := ((56643426053 : Rat) / 1099511627776)
def q11EdgeS001G030082E0AtanIndex : Nat := 0
theorem q11EdgeS001G030082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082E0AtanArgument = q11EdgeS001G030082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082E0AtanArgument = N3.frac (481191995448294169561) (24789517930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (0 : Int) * 24789517930000000000 ≤ (481191995448294169561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481191995448294169561 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082E0AtanMagnitude = N3.frac (481191995448294169561) (24789517930000000000) := rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481191995448294169561 : Int) * 24789517930000000000 = (481191995448294169561 : Int) * 24789517930000000000 := rfl
  have hBridge11 : q11EdgeS001G030082E0AtanArgument = q11EdgeS001G030082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082E0AtanMagnitude = q11EdgeS001G030082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G030082E0AtanMagnitude = N3.frac (481191995448294169561) (24789517930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (1 : Int) * 24789517930000000000 < (481191995448294169561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456402477518294169560 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (481191995448294169561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (481191995448294169561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24789517930000000000 * (481191995448294169561 : Int) = (24789517930000000000 : Int) * 1 * (481191995448294169561 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082E0AtanMagnitude) = N3.frac (24789517930000000000) (481191995448294169561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082E0AtanReduced = N3.frac (24789517930000000000) (481191995448294169561) := rfl
  have hInt14 : (481191995448294169561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (481191995448294169561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24789517930000000000 : Int) * 481191995448294169561 = (24789517930000000000 : Int) * 481191995448294169561 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082E0AtanMagnitude) = q11EdgeS001G030082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082E0AtanIndex_exact : atIdx q11EdgeS001G030082E0AtanReduced = q11EdgeS001G030082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G030082E0AtanReduced = N3.frac (24789517930000000000) (481191995448294169561) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (481191995448294169561 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 481191995448294169560 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24789517930000000000 : Int) * 8 < (1 : Int) * 481191995448294169561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282875852008294169560 rfl
  have hBridge13 : q11EdgeS001G030082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082E0AtanIndex]
theorem q11EdgeS001G030082E0AtanRatio_exact : (q11EdgeS001G030082E0AtanReduced - (q11EdgeS001G030082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082E0AtanReduced * ((q11EdgeS001G030082E0AtanIndex : Rat) / 4)) = q11EdgeS001G030082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G030082E0AtanReduced = N3.frac (24789517930000000000) (481191995448294169561) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (481191995448294169561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (481191995448294169561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24789517930000000000 : Int) * 1 - (0 : Int) * 481191995448294169561) * (481191995448294169561 : Int) = (24789517930000000000 : Int) * 481191995448294169561 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082E0AtanReduced - ((q11EdgeS001G030082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (24789517930000000000) (481191995448294169561) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (481191995448294169561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24789517930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 481191995448294169561 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082E0AtanReduced * ((q11EdgeS001G030082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082E0AtanReduced * ((q11EdgeS001G030082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (481191995448294169561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481191995448294169561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24789517930000000000 : Int) * 1 * (481191995448294169561 : Int) = (24789517930000000000 : Int) * 481191995448294169561 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082E0AtanReduced - ((q11EdgeS001G030082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082E0AtanReduced * ((q11EdgeS001G030082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24789517930000000000) (481191995448294169561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082E0AtanRatio = N3.frac (24789517930000000000) (481191995448294169561) := rfl
  have hInt35 : (481191995448294169561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (481191995448294169561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24789517930000000000 : Int) * 481191995448294169561 = (24789517930000000000 : Int) * 481191995448294169561 := rfl
  have hBridge38 : ((q11EdgeS001G030082E0AtanReduced - ((q11EdgeS001G030082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082E0AtanReduced * ((q11EdgeS001G030082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082E0AtanDown_exact : rdn q11EdgeS001G030082E0AtanRatio = q11EdgeS001G030082E0AtanDown := by
  have hBridge1 : q11EdgeS001G030082E0AtanRatio = N3.frac (24789517930000000000) (481191995448294169561) := rfl
  have hInt2 : 0 < (481191995448294169561 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (56643426052 : Int) * 481191995448294169561 ≤ (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866640608747196828 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 < ((56643426052 : Int)+1) * 481191995448294169561 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 474325354839546972732 rfl
  have hBridge5 : (rdn q11EdgeS001G030082E0AtanRatio) = N3.frac (56643426052) 1099511627776 := root129_rdn_cert (56643426052 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56643426052 : Int) * 274877906944 = (14160856513 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082E0AtanRatio) = q11EdgeS001G030082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082E0AtanUp_exact : rup q11EdgeS001G030082E0AtanRatio = q11EdgeS001G030082E0AtanUp := by
  have hBridge1 : q11EdgeS001G030082E0AtanRatio = N3.frac (24789517930000000000) (481191995448294169561) := rfl
  have hInt2 : 0 < (481191995448294169561 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((56643426053 : Int)-1) * 481191995448294169561 < (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6866640608747196827 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 ≤ (56643426053 : Int) * 481191995448294169561 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 474325354839546972733 rfl
  have hBridge5 : (rup q11EdgeS001G030082E0AtanRatio) = N3.frac (56643426053) 1099511627776 := root129_rup_cert (56643426053 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082E0AtanUp = N3.frac (56643426053) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (56643426053 : Int) * 1099511627776 = (56643426053 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082E0AtanRatio) = q11EdgeS001G030082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082E0AtanH0 : Rat := ((8525460133744419023731605373252978247689375582188888121603457253293249248057363434683300267368191278867431693027331653 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G030082E0AtanH1 : Rat := ((37584593477411492245044790356457132881175146539147138324984950043366368775732139323210725841723 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G030082E0AtanH2 : Rat := ((298366368433480835913074463714898262425436261320559016078706985666493253 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G030082E0AtanH3 : Rat := ((564025945894760603777917199467137070651006863679 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G030082E0AtanH4 : Rat := ((829331732270421586937975 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G030082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082E0AtanP1 : Rat := ((200529857181774519169 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G030082E0AtanP2 : Rat := ((40212223621342885703448633485121148450561 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G030082E0AtanP3 : Rat := ((8063751459749468631565805854440055203314778375090795143303809 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G030082E0AtanP4 : Rat := ((1617022928572886744808158251786749859765664671860009886186935740217243331061214721 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G030082E0AtanP5 : Rat := ((324261376926375758340160186071963517240574881042221581238695961195169613139399548354749085414839486849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G030082E0AtanP6 : Rat := ((65024087604611686224088704056204595187138254671304245346698785482163741376423351491256516840678828014708309212291673908481 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G030082E0AtanH6_exact : hsum (-q11EdgeS001G030082E0AtanDown ^ 2) 6 0 = q11EdgeS001G030082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14160856513 : Int) * (14160856513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (200529857181774519169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0AtanDown ^ 2) = (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) := pow_two q11EdgeS001G030082E0AtanDown
  have hBridge8 : (q11EdgeS001G030082E0AtanDown ^ 2) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082E0AtanDown ^ 2)) = N3.frac (-200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082E0AtanH5_exact : hsum (-q11EdgeS001G030082E0AtanDown ^ 2) 5 1 = q11EdgeS001G030082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14160856513 : Int) * (14160856513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (200529857181774519169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0AtanDown ^ 2) = (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) := pow_two q11EdgeS001G030082E0AtanDown
  have hBridge8 : (q11EdgeS001G030082E0AtanDown ^ 2) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082E0AtanDown ^ 2)) = N3.frac (-200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-200529857181774519169 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH6)) = q11EdgeS001G030082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082E0AtanDown ^ 2) 5 0 q11EdgeS001G030082E0AtanH6 q11EdgeS001G030082E0AtanH5 q11EdgeS001G030082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_93063078ff607413 : q11EdgeS001G030082E0AtanH4 = N3.frac (829331732270421586937975) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E0AtanH4_exact : hsum (-q11EdgeS001G030082E0AtanDown ^ 2) 4 2 = q11EdgeS001G030082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14160856513 : Int) * (14160856513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (200529857181774519169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0AtanDown ^ 2) = (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) := pow_two q11EdgeS001G030082E0AtanDown
  have hBridge8 : (q11EdgeS001G030082E0AtanDown ^ 2) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082E0AtanDown ^ 2)) = N3.frac (-200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082E0AtanH4 = N3.frac (829331732270421586937975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_93063078ff607413
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-200529857181774519169 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-200529857181774519169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH5) = N3.frac (-200529857181774519169) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-200529857181774519169 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (829331732270421586937975 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH5)) = N3.frac (829331732270421586937975) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (829331732270421586937975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (829331732270421586937975 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH5)) = q11EdgeS001G030082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082E0AtanDown ^ 2) 4 1 q11EdgeS001G030082E0AtanH5 q11EdgeS001G030082E0AtanH4 q11EdgeS001G030082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_63364953bbed3b0f : q11EdgeS001G030082E0AtanH3 = N3.frac (564025945894760603777917199467137070651006863679) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E0AtanH3_exact : hsum (-q11EdgeS001G030082E0AtanDown ^ 2) 3 3 = q11EdgeS001G030082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14160856513 : Int) * (14160856513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (200529857181774519169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0AtanDown ^ 2) = (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) := pow_two q11EdgeS001G030082E0AtanDown
  have hBridge8 : (q11EdgeS001G030082E0AtanDown ^ 2) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082E0AtanDown ^ 2)) = N3.frac (-200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082E0AtanH3 = N3.frac (564025945894760603777917199467137070651006863679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_63364953bbed3b0f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082E0AtanH4 = N3.frac (829331732270421586937975) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_93063078ff607413
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-200529857181774519169 : Int) * (829331732270421586937975 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-166305773828501303023434919266143336651542775 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH4) = N3.frac (-166305773828501303023434919266143336651542775) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-166305773828501303023434919266143336651542775 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564025945894760603777917199467137070651006863679 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH4)) = N3.frac (564025945894760603777917199467137070651006863679) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564025945894760603777917199467137070651006863679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564025945894760603777917199467137070651006863679 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH4)) = q11EdgeS001G030082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082E0AtanDown ^ 2) 3 2 q11EdgeS001G030082E0AtanH4 q11EdgeS001G030082E0AtanH3 q11EdgeS001G030082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_862eac4534d0b5a2 : q11EdgeS001G030082E0AtanH2 = N3.frac (298366368433480835913074463714898262425436261320559016078706985666493253) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E0AtanH2_exact : hsum (-q11EdgeS001G030082E0AtanDown ^ 2) 2 4 = q11EdgeS001G030082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14160856513 : Int) * (14160856513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (200529857181774519169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0AtanDown ^ 2) = (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) := pow_two q11EdgeS001G030082E0AtanDown
  have hBridge8 : (q11EdgeS001G030082E0AtanDown ^ 2) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082E0AtanDown ^ 2)) = N3.frac (-200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082E0AtanH2 = N3.frac (298366368433480835913074463714898262425436261320559016078706985666493253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_862eac4534d0b5a2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082E0AtanH3 = N3.frac (564025945894760603777917199467137070651006863679) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_63364953bbed3b0f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-200529857181774519169 : Int) * (564025945894760603777917199467137070651006863679 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-113104042377091626038679913995080496770479207314170318353968955362751 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH3) = N3.frac (-113104042377091626038679913995080496770479207314170318353968955362751) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-113104042377091626038679913995080496770479207314170318353968955362751 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298366368433480835913074463714898262425436261320559016078706985666493253 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH3)) = N3.frac (298366368433480835913074463714898262425436261320559016078706985666493253) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298366368433480835913074463714898262425436261320559016078706985666493253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298366368433480835913074463714898262425436261320559016078706985666493253 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH3)) = q11EdgeS001G030082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082E0AtanDown ^ 2) 2 3 q11EdgeS001G030082E0AtanH3 q11EdgeS001G030082E0AtanH2 q11EdgeS001G030082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0815d7ee0bb9ead8 : q11EdgeS001G030082E0AtanH1 = N3.frac (37584593477411492245044790356457132881175146539147138324984950043366368775732139323210725841723) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E0AtanH1_exact : hsum (-q11EdgeS001G030082E0AtanDown ^ 2) 1 5 = q11EdgeS001G030082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14160856513 : Int) * (14160856513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (200529857181774519169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0AtanDown ^ 2) = (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) := pow_two q11EdgeS001G030082E0AtanDown
  have hBridge8 : (q11EdgeS001G030082E0AtanDown ^ 2) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082E0AtanDown ^ 2)) = N3.frac (-200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082E0AtanH1 = N3.frac (37584593477411492245044790356457132881175146539147138324984950043366368775732139323210725841723) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0815d7ee0bb9ead8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082E0AtanH2 = N3.frac (298366368433480835913074463714898262425436261320559016078706985666493253) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_862eac4534d0b5a2
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-200529857181774519169 : Int) * (298366368433480835913074463714898262425436261320559016078706985666493253 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-59831365249810629196085965348175535055989375799363586770925460702597643894323007058457666757 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH2) = N3.frac (-59831365249810629196085965348175535055989375799363586770925460702597643894323007058457666757) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-59831365249810629196085965348175535055989375799363586770925460702597643894323007058457666757 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37584593477411492245044790356457132881175146539147138324984950043366368775732139323210725841723 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH2)) = N3.frac (37584593477411492245044790356457132881175146539147138324984950043366368775732139323210725841723) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37584593477411492245044790356457132881175146539147138324984950043366368775732139323210725841723 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37584593477411492245044790356457132881175146539147138324984950043366368775732139323210725841723 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH2)) = q11EdgeS001G030082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082E0AtanDown ^ 2) 1 4 q11EdgeS001G030082E0AtanH2 q11EdgeS001G030082E0AtanH1 q11EdgeS001G030082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a77a2f38327f364a : q11EdgeS001G030082E0AtanH0 = N3.frac (8525460133744419023731605373252978247689375582188888121603457253293249248057363434683300267368191278867431693027331653) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E0AtanH0_exact : hsum (-q11EdgeS001G030082E0AtanDown ^ 2) 0 6 = q11EdgeS001G030082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14160856513 : Int) * (14160856513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (200529857181774519169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082E0AtanDown ^ 2) = (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) := pow_two q11EdgeS001G030082E0AtanDown
  have hBridge8 : (q11EdgeS001G030082E0AtanDown ^ 2) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082E0AtanDown ^ 2)) = N3.frac (-200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082E0AtanH0 = N3.frac (8525460133744419023731605373252978247689375582188888121603457253293249248057363434683300267368191278867431693027331653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a77a2f38327f364a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082E0AtanH1 = N3.frac (37584593477411492245044790356457132881175146539147138324984950043366368775732139323210725841723) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0815d7ee0bb9ead8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-200529857181774519169 : Int) * (37584593477411492245044790356457132881175146539147138324984950043366368775732139323210725841723 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-7536833162260380677574248434373116973205453571285172424095037063714873082501238351101768455323264594753681123488187 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH1) = N3.frac (-7536833162260380677574248434373116973205453571285172424095037063714873082501238351101768455323264594753681123488187) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-7536833162260380677574248434373116973205453571285172424095037063714873082501238351101768455323264594753681123488187 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8525460133744419023731605373252978247689375582188888121603457253293249248057363434683300267368191278867431693027331653 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH1)) = N3.frac (8525460133744419023731605373252978247689375582188888121603457253293249248057363434683300267368191278867431693027331653) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8525460133744419023731605373252978247689375582188888121603457253293249248057363434683300267368191278867431693027331653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8525460133744419023731605373252978247689375582188888121603457253293249248057363434683300267368191278867431693027331653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082E0AtanDown ^ 2)) * q11EdgeS001G030082E0AtanH1)) = q11EdgeS001G030082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082E0AtanDown ^ 2) 0 5 q11EdgeS001G030082E0AtanH1 q11EdgeS001G030082E0AtanH0 q11EdgeS001G030082E0AtanH1_exact hBridge33
theorem q11EdgeS001G030082E0AtanP0_exact : (q11EdgeS001G030082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G030082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6f27e37eca67f4ae : q11EdgeS001G030082E0AtanP1 = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E0AtanP1_exact : (q11EdgeS001G030082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G030082E0AtanP1 = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6f27e37eca67f4ae
  have hBridge2 : q11EdgeS001G030082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14160856513 : Int) * (14160856513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (200529857181774519169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E0AtanDown ^ 2) = (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) := pow_two q11EdgeS001G030082E0AtanDown
  have hBridge10 : (q11EdgeS001G030082E0AtanDown ^ 2) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (200529857181774519169 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (200529857181774519169 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082E0AtanP0 * (q11EdgeS001G030082E0AtanDown ^ 2)) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200529857181774519169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (200529857181774519169 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082E0AtanP0 * (q11EdgeS001G030082E0AtanDown ^ 2)) = q11EdgeS001G030082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E0AtanDown ^ 2) 0 q11EdgeS001G030082E0AtanP0 q11EdgeS001G030082E0AtanP1 q11EdgeS001G030082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_0109b11c4b2eb4ad : q11EdgeS001G030082E0AtanP2 = N3.frac (40212223621342885703448633485121148450561) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E0AtanP2_exact : (q11EdgeS001G030082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G030082E0AtanP2 = N3.frac (40212223621342885703448633485121148450561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0109b11c4b2eb4ad
  have hBridge2 : q11EdgeS001G030082E0AtanP1 = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6f27e37eca67f4ae
  have hBridge3 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14160856513 : Int) * (14160856513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (200529857181774519169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E0AtanDown ^ 2) = (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) := pow_two q11EdgeS001G030082E0AtanDown
  have hBridge10 : (q11EdgeS001G030082E0AtanDown ^ 2) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200529857181774519169 : Int) * (200529857181774519169 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (40212223621342885703448633485121148450561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082E0AtanP1 * (q11EdgeS001G030082E0AtanDown ^ 2)) = N3.frac (40212223621342885703448633485121148450561) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (40212223621342885703448633485121148450561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (40212223621342885703448633485121148450561 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082E0AtanP1 * (q11EdgeS001G030082E0AtanDown ^ 2)) = q11EdgeS001G030082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E0AtanDown ^ 2) 1 q11EdgeS001G030082E0AtanP1 q11EdgeS001G030082E0AtanP2 q11EdgeS001G030082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e5253d0adb51dd7e : q11EdgeS001G030082E0AtanP3 = N3.frac (8063751459749468631565805854440055203314778375090795143303809) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E0AtanP3_exact : (q11EdgeS001G030082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G030082E0AtanP3 = N3.frac (8063751459749468631565805854440055203314778375090795143303809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e5253d0adb51dd7e
  have hBridge2 : q11EdgeS001G030082E0AtanP2 = N3.frac (40212223621342885703448633485121148450561) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_0109b11c4b2eb4ad
  have hBridge3 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14160856513 : Int) * (14160856513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (200529857181774519169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E0AtanDown ^ 2) = (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) := pow_two q11EdgeS001G030082E0AtanDown
  have hBridge10 : (q11EdgeS001G030082E0AtanDown ^ 2) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (40212223621342885703448633485121148450561 : Int) * (200529857181774519169 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (8063751459749468631565805854440055203314778375090795143303809 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082E0AtanP2 * (q11EdgeS001G030082E0AtanDown ^ 2)) = N3.frac (8063751459749468631565805854440055203314778375090795143303809) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8063751459749468631565805854440055203314778375090795143303809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (8063751459749468631565805854440055203314778375090795143303809 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082E0AtanP2 * (q11EdgeS001G030082E0AtanDown ^ 2)) = q11EdgeS001G030082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E0AtanDown ^ 2) 2 q11EdgeS001G030082E0AtanP2 q11EdgeS001G030082E0AtanP3 q11EdgeS001G030082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_859a07eb837a09b7 : q11EdgeS001G030082E0AtanP4 = N3.frac (1617022928572886744808158251786749859765664671860009886186935740217243331061214721) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E0AtanP4_exact : (q11EdgeS001G030082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G030082E0AtanP4 = N3.frac (1617022928572886744808158251786749859765664671860009886186935740217243331061214721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_859a07eb837a09b7
  have hBridge2 : q11EdgeS001G030082E0AtanP3 = N3.frac (8063751459749468631565805854440055203314778375090795143303809) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_e5253d0adb51dd7e
  have hBridge3 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14160856513 : Int) * (14160856513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (200529857181774519169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E0AtanDown ^ 2) = (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) := pow_two q11EdgeS001G030082E0AtanDown
  have hBridge10 : (q11EdgeS001G030082E0AtanDown ^ 2) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8063751459749468631565805854440055203314778375090795143303809 : Int) * (200529857181774519169 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1617022928572886744808158251786749859765664671860009886186935740217243331061214721 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082E0AtanP3 * (q11EdgeS001G030082E0AtanDown ^ 2)) = N3.frac (1617022928572886744808158251786749859765664671860009886186935740217243331061214721) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1617022928572886744808158251786749859765664671860009886186935740217243331061214721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1617022928572886744808158251786749859765664671860009886186935740217243331061214721 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082E0AtanP3 * (q11EdgeS001G030082E0AtanDown ^ 2)) = q11EdgeS001G030082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E0AtanDown ^ 2) 3 q11EdgeS001G030082E0AtanP3 q11EdgeS001G030082E0AtanP4 q11EdgeS001G030082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_273bc7466f0a7f82 : q11EdgeS001G030082E0AtanP5 = N3.frac (324261376926375758340160186071963517240574881042221581238695961195169613139399548354749085414839486849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E0AtanP5_exact : (q11EdgeS001G030082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G030082E0AtanP5 = N3.frac (324261376926375758340160186071963517240574881042221581238695961195169613139399548354749085414839486849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_273bc7466f0a7f82
  have hBridge2 : q11EdgeS001G030082E0AtanP4 = N3.frac (1617022928572886744808158251786749859765664671860009886186935740217243331061214721) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_859a07eb837a09b7
  have hBridge3 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14160856513 : Int) * (14160856513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (200529857181774519169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E0AtanDown ^ 2) = (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) := pow_two q11EdgeS001G030082E0AtanDown
  have hBridge10 : (q11EdgeS001G030082E0AtanDown ^ 2) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1617022928572886744808158251786749859765664671860009886186935740217243331061214721 : Int) * (200529857181774519169 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (324261376926375758340160186071963517240574881042221581238695961195169613139399548354749085414839486849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082E0AtanP4 * (q11EdgeS001G030082E0AtanDown ^ 2)) = N3.frac (324261376926375758340160186071963517240574881042221581238695961195169613139399548354749085414839486849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324261376926375758340160186071963517240574881042221581238695961195169613139399548354749085414839486849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (324261376926375758340160186071963517240574881042221581238695961195169613139399548354749085414839486849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082E0AtanP4 * (q11EdgeS001G030082E0AtanDown ^ 2)) = q11EdgeS001G030082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E0AtanDown ^ 2) 4 q11EdgeS001G030082E0AtanP4 q11EdgeS001G030082E0AtanP5 q11EdgeS001G030082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9ed3b0f348c2ea48 : q11EdgeS001G030082E0AtanP6 = N3.frac (65024087604611686224088704056204595187138254671304245346698785482163741376423351491256516840678828014708309212291673908481) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E0AtanP6_exact : (q11EdgeS001G030082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G030082E0AtanP6 = N3.frac (65024087604611686224088704056204595187138254671304245346698785482163741376423351491256516840678828014708309212291673908481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9ed3b0f348c2ea48
  have hBridge2 : q11EdgeS001G030082E0AtanP5 = N3.frac (324261376926375758340160186071963517240574881042221581238695961195169613139399548354749085414839486849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_273bc7466f0a7f82
  have hBridge3 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14160856513 : Int) * (14160856513 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (200529857181774519169 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082E0AtanDown ^ 2) = (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanDown) := pow_two q11EdgeS001G030082E0AtanDown
  have hBridge10 : (q11EdgeS001G030082E0AtanDown ^ 2) = N3.frac (200529857181774519169) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (324261376926375758340160186071963517240574881042221581238695961195169613139399548354749085414839486849 : Int) * (200529857181774519169 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (65024087604611686224088704056204595187138254671304245346698785482163741376423351491256516840678828014708309212291673908481 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082E0AtanP5 * (q11EdgeS001G030082E0AtanDown ^ 2)) = N3.frac (65024087604611686224088704056204595187138254671304245346698785482163741376423351491256516840678828014708309212291673908481) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65024087604611686224088704056204595187138254671304245346698785482163741376423351491256516840678828014708309212291673908481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (65024087604611686224088704056204595187138254671304245346698785482163741376423351491256516840678828014708309212291673908481 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082E0AtanP5 * (q11EdgeS001G030082E0AtanDown ^ 2)) = q11EdgeS001G030082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082E0AtanDown ^ 2) 5 q11EdgeS001G030082E0AtanP5 q11EdgeS001G030082E0AtanP6 q11EdgeS001G030082E0AtanP5_exact hBridge19
def q11EdgeS001G030082E0AtanSeries : QI := ⟨((118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407 : Rat) / (45045 * 2 ^ 494)), ((118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G030082E0AtanShifted : QI := ⟨((118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407 : Rat) / (45045 * 2 ^ 494)), ((118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G030082E0AtanPositive : QI := ⟨((66764437865262336383450901682004905861494089637738690290943160463147441045420253774605210190448637986463318054400468011404278376366895402829380860664341125915899633563 : Rat) / (859165191650390625 * 2 ^ 494)), ((66764437865302302875419790690600715713555217276851028870707408114162264061348011422157947319751104111594822082487906381122205411342483760943163588643033036913062666341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G030082E0AtanValue : QI := ⟨((835257715427 : Rat) / 549755813888), ((208814428857 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_c55abc1de32c4809 : q11EdgeS001G030082E0AtanSeries.lo = N3.frac (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9e435ac01c9e05a : q11EdgeS001G030082E0AtanSeries.hi = N3.frac (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E0AtanSeries_exact : atser q11EdgeS001G030082E0AtanRatio = q11EdgeS001G030082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082E0AtanRatio q11EdgeS001G030082E0AtanDown q11EdgeS001G030082E0AtanUp q11EdgeS001G030082E0AtanH0 q11EdgeS001G030082E0AtanP6 q11EdgeS001G030082E0AtanSeries
    q11EdgeS001G030082E0AtanDown_exact q11EdgeS001G030082E0AtanUp_exact q11EdgeS001G030082E0AtanH0_exact q11EdgeS001G030082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082E0AtanDown = N3.frac (14160856513) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G030082E0AtanUp = N3.frac (56643426053) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G030082E0AtanH0 = N3.frac (8525460133744419023731605373252978247689375582188888121603457253293249248057363434683300267368191278867431693027331653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_a77a2f38327f364a
  have hBridge7 : q11EdgeS001G030082E0AtanP6 = N3.frac (65024087604611686224088704056204595187138254671304245346698785482163741376423351491256516840678828014708309212291673908481) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_9ed3b0f348c2ea48
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (14160856513 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14160856513 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14160856513 : Int) * (8525460133744419023731605373252978247689375582188888121603457253293249248057363434683300267368191278867431693027331653 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (120727817661256507209610805513775233015439421413942683153036653648614799313285467591643062683495492840379669353788706125396105989 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanH0) = N3.frac (120727817661256507209610805513775233015439421413942683153036653648614799313285467591643062683495492840379669353788706125396105989) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14160856513 : Int) * (65024087604611686224088704056204595187138254671304245346698785482163741376423351491256516840678828014708309212291673908481 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (920796774457647965702298902324034359816315207493591396922349439444288262402772201610248109057020965033289020304098450122585334786753 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanP6) = N3.frac (920796774457647965702298902324034359816315207493591396922349439444288262402772201610248109057020965033289020304098450122585334786753) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (920796774457647965702298902324034359816315207493591396922349439444288262402772201610248109057020965033289020304098450122585334786753 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (920796774457647965702298902324034359816315207493591396922349439444288262402772201610248109057020965033289020304098450122585334786753 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanP6) / (13 : Rat)) = N3.frac (920796774457647965702298902324034359816315207493591396922349439444288262402772201610248109057020965033289020304098450122585334786753) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((120727817661256507209610805513775233015439421413942683153036653648614799313285467591643062683495492840379669353788706125396105989 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (920796774457647965702298902324034359816315207493591396922349439444288262402772201610248109057020965033289020304098450122585334786753 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanH0) - ((q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanP6) / (13 : Rat))) = N3.frac (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((120727817661256507209610805513775233015439421413942683153036653648614799313285467591643062683495492840379669353788706125396105989 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (920796774457647965702298902324034359816315207493591396922349439444288262402772201610248109057020965033289020304098450122585334786753 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (118585167932091274706108394805842865844838379865791853538266961762707570793816350731156682689915237748823549743729477666997412137677425979155820484570697 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanH0) + ((q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanP6) / (13 : Rat))) = N3.frac (118585167932091274706108394805842865844838379865791853538266961762707570793816350731156682689915237748823549743729477666997412137677425979155820484570697) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((56643426053 : Int) * 274877906944 - (14160856513 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G030082E0AtanUp - q11EdgeS001G030082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((118585167932091274706108394805842865844838379865791853538266961762707570793816350731156682689915237748823549743729477666997412137677425979155820484570697 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanH0) + ((q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G030082E0AtanUp - q11EdgeS001G030082E0AtanDown)) = N3.frac (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082E0AtanSeries.lo = N3.frac (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c55abc1de32c4809
  have hBridge52 : q11EdgeS001G030082E0AtanSeries.hi = N3.frac (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b9e435ac01c9e05a
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanH0) - ((q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanP6) / (13 : Rat))) = q11EdgeS001G030082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanH0) + ((q11EdgeS001G030082E0AtanDown * q11EdgeS001G030082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G030082E0AtanUp - q11EdgeS001G030082E0AtanDown)) = q11EdgeS001G030082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b4c8eac5b5974660 : q11EdgeS001G030082E0AtanShifted.lo = N3.frac (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa1342340199bb06 : q11EdgeS001G030082E0AtanShifted.hi = N3.frac (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E0AtanShifted_exact : atanS q11EdgeS001G030082E0AtanReduced = q11EdgeS001G030082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082E0AtanReduced q11EdgeS001G030082E0AtanRatio q11EdgeS001G030082E0AtanIndex q11EdgeS001G030082E0AtanSeries q11EdgeS001G030082E0AtanShifted
    q11EdgeS001G030082E0AtanIndex_exact q11EdgeS001G030082E0AtanRatio_exact q11EdgeS001G030082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082E0AtanSeries.lo = N3.frac (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c55abc1de32c4809
  have hBridge5 : q11EdgeS001G030082E0AtanSeries.hi = N3.frac (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b9e435ac01c9e05a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082E0AtanSeries.lo) = N3.frac (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082E0AtanSeries.hi) = N3.frac (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082E0AtanShifted.lo = N3.frac (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4c8eac5b5974660
  have hBridge17 : q11EdgeS001G030082E0AtanShifted.hi = N3.frac (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aa1342340199bb06
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082E0AtanSeries.lo) = q11EdgeS001G030082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082E0AtanSeries.hi) = q11EdgeS001G030082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_446057eb0ffbe662 : q11EdgeS001G030082E0AtanPositive.lo = N3.frac (66764437865262336383450901682004905861494089637738690290943160463147441045420253774605210190448637986463318054400468011404278376366895402829380860664341125915899633563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1f646bf95da04e21 : q11EdgeS001G030082E0AtanPositive.hi = N3.frac (66764437865302302875419790690600715713555217276851028870707408114162264061348011422157947319751104111594822082487906381122205411342483760943163588643033036913062666341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G030082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082E0AtanPositive_exact : atanP q11EdgeS001G030082E0AtanMagnitude = q11EdgeS001G030082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082E0AtanMagnitude q11EdgeS001G030082E0AtanReduced q11EdgeS001G030082E0AtanShifted q11EdgeS001G030082E0AtanPositive
    q11EdgeS001G030082E0AtanReduced_exact q11EdgeS001G030082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082E0AtanMagnitude = N3.frac (481191995448294169561) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (1 : Int) * 24789517930000000000 < (481191995448294169561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 456402477518294169560 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082E0AtanShifted.lo = N3.frac (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b4c8eac5b5974660
  have hBridge24 : q11EdgeS001G030082E0AtanShifted.hi = N3.frac (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_aa1342340199bb06
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (118585167934186663527605713998469700464122550377789279144165217252331873259230232122073035295113847405105244451613288725285684776718454211498921104059977 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66764437865262336383450901682004905861494089637738690290943160463147441045420253774605210190448637986463318054400468011404278376366895402829380860664341125915899633563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082E0AtanShifted.hi) = N3.frac (66764437865262336383450901682004905861494089637738690290943160463147441045420253774605210190448637986463318054400468011404278376366895402829380860664341125915899633563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (118585167932091268324986747814342463527906986760233740011202573832119190121934735382239024238703880589804153978574189986304501430275166629639450412372407 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (66764437865302302875419790690600715713555217276851028870707408114162264061348011422157947319751104111594822082487906381122205411342483760943163588643033036913062666341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082E0AtanShifted.lo) = N3.frac (66764437865302302875419790690600715713555217276851028870707408114162264061348011422157947319751104111594822082487906381122205411342483760943163588643033036913062666341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082E0AtanPositive.lo = N3.frac (66764437865262336383450901682004905861494089637738690290943160463147441045420253774605210190448637986463318054400468011404278376366895402829380860664341125915899633563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_446057eb0ffbe662
  have hBridge46 : q11EdgeS001G030082E0AtanPositive.hi = N3.frac (66764437865302302875419790690600715713555217276851028870707408114162264061348011422157947319751104111594822082487906381122205411342483760943163588643033036913062666341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1f646bf95da04e21
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (66764437865262336383450901682004905861494089637738690290943160463147441045420253774605210190448637986463318054400468011404278376366895402829380860664341125915899633563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66764437865262336383450901682004905861494089637738690290943160463147441045420253774605210190448637986463318054400468011404278376366895402829380860664341125915899633563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082E0AtanShifted.hi) = q11EdgeS001G030082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (66764437865302302875419790690600715713555217276851028870707408114162264061348011422157947319751104111594822082487906381122205411342483760943163588643033036913062666341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (66764437865302302875419790690600715713555217276851028870707408114162264061348011422157947319751104111594822082487906381122205411342483760943163588643033036913062666341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082E0AtanShifted.lo) = q11EdgeS001G030082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082E0AtanValue_exact : atanI q11EdgeS001G030082E0AtanArgument = q11EdgeS001G030082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082E0AtanArgument q11EdgeS001G030082E0AtanMagnitude q11EdgeS001G030082E0AtanPositive q11EdgeS001G030082E0AtanValue
    q11EdgeS001G030082E0AtanMagnitude_exact q11EdgeS001G030082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082E0AtanArgument = N3.frac (481191995448294169561) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (0 : Int) * 24789517930000000000 ≤ (481191995448294169561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481191995448294169561 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082E0AtanPositive.lo = N3.frac (66764437865262336383450901682004905861494089637738690290943160463147441045420253774605210190448637986463318054400468011404278376366895402829380860664341125915899633563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_446057eb0ffbe662
  have hBridge10 : q11EdgeS001G030082E0AtanPositive.hi = N3.frac (66764437865302302875419790690600715713555217276851028870707408114162264061348011422157947319751104111594822082487906381122205411342483760943163588643033036913062666341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1f646bf95da04e21
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1670515430854 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (66764437865262336383450901682004905861494089637738690290943160463147441045420253774605210190448637986463318054400468011404278376366895402829380860664341125915899633563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 346309078613072906543924924280778221430454911519407528844762085763620808548655097466715758850662781949720569204833319427744736522369936465341131931384978296052645888 rfl
  have hInt13 : (66764437865262336383450901682004905861494089637738690290943160463147441045420253774605210190448637986463318054400468011404278376366895402829380860664341125915899633563 : Int) * 1099511627776 < ((1670515430854 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43597179499194386488013589830729589354333796131087975436921089553712901058681451889508030620054023418329780715908842095673959658625611567166484173668615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G030082E0AtanPositive.lo) = N3.frac (1670515430854) 1099511627776 := root129_rdn_cert (1670515430854 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1670515430856 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (66764437865302302875419790690600715713555217276851028870707408114162264061348011422157947319751104111594822082487906381122205411342483760943163588643033036913062666341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 346443142015198503440156661978609780177479431543973658371342993565484823661051954079886074385272563190405230728818098732480394374852693478877130026226466087675887615 rfl
  have hInt17 : (66764437865302302875419790690600715713555217276851028870707408114162264061348011422157947319751104111594822082487906381122205411342483760943163588643033036913062666341 : Int) * 1099511627776 ≤ (1670515430856 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 43597045435792260891117358093031757795586771611063409307394508645911037043569055032894860304519413637089096054384857316369224000773128810152948175573773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G030082E0AtanPositive.hi) = N3.frac (1670515430856) 1099511627776 := root129_rup_cert (1670515430856 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082E0AtanValue.lo = N3.frac (835257715427) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G030082E0AtanValue.hi = N3.frac (208814428857) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1670515430854 : Int) * 549755813888 = (835257715427 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082E0AtanPositive.lo) = q11EdgeS001G030082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1670515430856 : Int) * 137438953472 = (208814428857 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082E0AtanPositive.hi) = q11EdgeS001G030082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082E0 : EV := ⟨⟨((-59848589777 : Rat) / 549755813888), ((-119697179265 : Rat) / 1099511627776)⟩, ⟨((1927111664243 : Rat) / 2199023255552), ((1927111664483 : Rat) / 2199023255552)⟩, ⟨((835257715427 : Rat) / 549755813888), ((208814428857 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G030082E0AtU_exact : edge q11EdgeS001G030082E0U q11EdgeS001G030082Y = q11EdgeS001G030082E0 := by
  refine q11Edge082_exact q11EdgeS001G030082E0U q11EdgeS001G030082Y q11EdgeS001G030082E0LogArgument q11EdgeS001G030082E0AtanArgument q11EdgeS001G030082E0LogValue q11EdgeS001G030082E0AtanValue q11EdgeS001G030082E0
    q11EdgeS001G030082E0LogArgument_exact q11EdgeS001G030082E0AtanArgument_exact q11EdgeS001G030082E0LogValue_exact q11EdgeS001G030082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082E0U = N3.frac (481191995448294169561) (200585915790318445000) := rfl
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
  have hInt18 : (0 : Int) * 200585915790318445000 ≤ (481191995448294169561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 481191995448294169561 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082E0LogValue.lo = N3.frac (1927111664243) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G030082E0LogValue.hi = N3.frac (1927111664483) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1927111664243 : Int) * (2199023255552 : Int) = (1927111664243 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E0LogValue.lo) = N3.frac (1927111664243) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1927111664483 : Int) * (2199023255552 : Int) = (1927111664483 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E0LogValue.hi) = N3.frac (1927111664483) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082E0AtanValue.lo = N3.frac (835257715427) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G030082E0AtanValue.hi = N3.frac (208814428857) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1927111664243 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-271911591309 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E0LogValue.lo) - (1 : Rat)) = N3.frac (-271911591309) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (481191995448294169561 : Int) * (-271911591309 : Int) * (441093093559105389926694256640000 : Int) = (-130841681207498752474878179945349 : Int) * 200585915790318445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E0LogValue.lo) - (1 : Rat))) = N3.frac (-130841681207498752474878179945349) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (835257715427 : Int) * (172301989671525542940114944 : Int) = (32352556426169459540796875 : Int) * 40117183158063689 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082E0AtanValue.lo) = N3.frac (32352556426169459540796875) (172301989671525542940114944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-130841681207498752474878179945349 : Int) * 172301989671525542940114944 + (32352556426169459540796875 : Int) * 441093093559105389926694256640000) * (441093093559105389926694256640000 : Int) = (-48019136756504936050438179945349 : Int) * 441093093559105389926694256640000 * 172301989671525542940114944 := rfl
  have hBridge57 : ((q11EdgeS001G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082E0AtanValue.lo)) = N3.frac (-48019136756504936050438179945349) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1927111664483 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-271911591069 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E0LogValue.hi) - (1 : Rat)) = N3.frac (-271911591069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (481191995448294169561 : Int) * (-271911591069 : Int) * (441093093559105389926694256640000 : Int) = (-130841681092012673567287579250709 : Int) * 200585915790318445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E0LogValue.hi) - (1 : Rat))) = N3.frac (-130841681092012673567287579250709) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (43075497417881385735028736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (208814428857 : Int) * (43075497417881385735028736 : Int) = (8088139106552048290640625 : Int) * 40117183158063689 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082E0AtanValue.hi) = N3.frac (8088139106552048290640625) (43075497417881385735028736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (43075497417881385735028736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (441093093559105389926694256640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-130841681092012673567287579250709 : Int) * 43075497417881385735028736 + (8088139106552048290640625 : Int) * 441093093559105389926694256640000) * (441093093559105389926694256640000 : Int) = (-48019136640919699071127579250709 : Int) * 441093093559105389926694256640000 * 43075497417881385735028736 := rfl
  have hBridge77 : ((q11EdgeS001G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082E0AtanValue.hi)) = N3.frac (-48019136640919699071127579250709) (441093093559105389926694256640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (441093093559105389926694256640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-119697179554 : Int) * 441093093559105389926694256640000 ≤ (-48019136756504936050438179945349 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230463576268637664929159028146176 rfl
  have hInt80 : (-48019136756504936050438179945349 : Int) * 1099511627776 < ((-119697179554 : Int)+1) * 441093093559105389926694256640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210629517290467724997535228493823 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082E0AtanValue.lo))) = N3.frac (-119697179554) 1099511627776 := root129_rdn_cert (-119697179554 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (441093093559105389926694256640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-119697179265 : Int)-1) * 441093093559105389926694256640000 < (-48019136640919699071127579250709 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282964689242793170097195834146815 rfl
  have hInt84 : (-48019136640919699071127579250709 : Int) * 1099511627776 ≤ (-119697179265 : Int) * 441093093559105389926694256640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 158128404316312219829498422493184 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082E0AtanValue.hi))) = N3.frac (-119697179265) 1099511627776 := root129_rup_cert (-119697179265 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082E0.g.lo = N3.frac (-59848589777) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-119697179554 : Int) * 549755813888 = (-59848589777 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082E0AtanValue.lo))) = q11EdgeS001G030082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082E0.g.hi = N3.frac (-119697179265) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-119697179265 : Int) * 1099511627776 = (-119697179265 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082E0AtanValue.hi))) = q11EdgeS001G030082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082E0.l.lo = N3.frac (1927111664243) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1927111664243 : Int) * 2199023255552 = (1927111664243 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E0LogValue.lo) = q11EdgeS001G030082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082E0.l.hi = N3.frac (1927111664483) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1927111664483 : Int) * 2199023255552 = (1927111664483 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082E0LogValue.hi) = q11EdgeS001G030082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082E0.a.lo = N3.frac (835257715427) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (835257715427 : Int) * 549755813888 = (835257715427 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G030082E0AtanValue.lo = q11EdgeS001G030082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082E0.a.hi = N3.frac (208814428857) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (208814428857 : Int) * 137438953472 = (208814428857 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G030082E0AtanValue.hi = q11EdgeS001G030082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082E0_exact : edge (q11EdgeS001G030082X) q11EdgeS001G030082Y = q11EdgeS001G030082E0 := by
  rw [q11EdgeS001G030082E0U_exact]
  exact q11EdgeS001G030082E0AtU_exact

end Li2Lean.P0.Q11Data
end
