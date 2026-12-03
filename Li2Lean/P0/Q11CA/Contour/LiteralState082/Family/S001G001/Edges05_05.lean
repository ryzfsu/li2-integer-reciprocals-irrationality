/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G001.Coordinates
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
def q11EdgeS001G001082P05U : Rat := ((153036061118368127317 : Rat) / 100101384004713102500)
def q11EdgeS001G001082P05LogArgument : Rat := ((23473202788536503001116370238533521618489 : Rat) / 10020287079659032166389933335175506250000)
def q11EdgeS001G001082P05AtanArgument : Rat := ((153036061118368127317 : Rat) / 7291555795000000000)
theorem q11EdgeS001G001082P05U_exact : q11EdgeS001G001082X - pinnedEdge 5 = q11EdgeS001G001082P05U := by
  have hBridge1 : q11EdgeS001G001082X = N3.frac (481249544244984184009) (200202768009426205000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200202768009426205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481249544244984184009 : Int) * 32 - (28 : Int) * 200202768009426205000) * (100101384004713102500 : Int) = (153036061118368127317 : Int) * 200202768009426205000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G001082X - pinnedEdge 5) = N3.frac (153036061118368127317) (100101384004713102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G001082P05U = N3.frac (153036061118368127317) (100101384004713102500) := rfl
  have hInt9 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (153036061118368127317 : Int) * 100101384004713102500 = (153036061118368127317 : Int) * 100101384004713102500 := rfl
  have hBridge12 : (q11EdgeS001G001082X - pinnedEdge 5) = q11EdgeS001G001082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G001082P05LogArgument_exact : q11EdgeS001G001082P05U ^ 2 + q11EdgeS001G001082Y ^ 2 = q11EdgeS001G001082P05LogArgument := by
  have hBridge1 : q11EdgeS001G001082P05U = N3.frac (153036061118368127317) (100101384004713102500) := rfl
  have hInt2 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (153036061118368127317 : Int) * (153036061118368127317 : Int) * (10020287079659032166389933335175506250000 : Int) = (23420036002624904919091370238533521618489 : Int) * 100101384004713102500 * 100101384004713102500 := rfl
  have hBridge6 : (q11EdgeS001G001082P05U * q11EdgeS001G001082P05U) = N3.frac (23420036002624904919091370238533521618489) (10020287079659032166389933335175506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05U ^ 2) = (q11EdgeS001G001082P05U * q11EdgeS001G001082P05U) := pow_two q11EdgeS001G001082P05U
  have hBridge8 : (q11EdgeS001G001082P05U ^ 2) = N3.frac (23420036002624904919091370238533521618489) (10020287079659032166389933335175506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt10 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2916622318000000 : Int) * (2916622318000000 : Int) * (1603245932745445146622389333628081 : Int) = (8506685745855693124000000000000 : Int) * 40040553601885241 * 40040553601885241 := rfl
  have hBridge14 : (q11EdgeS001G001082Y * q11EdgeS001G001082Y) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G001082Y ^ 2) = (q11EdgeS001G001082Y * q11EdgeS001G001082Y) := pow_two q11EdgeS001G001082Y
  have hBridge16 : (q11EdgeS001G001082Y ^ 2) = N3.frac (8506685745855693124000000000000) (1603245932745445146622389333628081) := hBridge15.trans hBridge14
  have hInt17 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1603245932745445146622389333628081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23420036002624904919091370238533521618489 : Int) * 1603245932745445146622389333628081 + (8506685745855693124000000000000 : Int) * 10020287079659032166389933335175506250000) * (10020287079659032166389933335175506250000 : Int) = (23473202788536503001116370238533521618489 : Int) * 10020287079659032166389933335175506250000 * 1603245932745445146622389333628081 := rfl
  have hBridge21 : ((q11EdgeS001G001082P05U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = N3.frac (23473202788536503001116370238533521618489) (10020287079659032166389933335175506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G001082P05LogArgument = N3.frac (23473202788536503001116370238533521618489) (10020287079659032166389933335175506250000) := rfl
  have hInt23 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23473202788536503001116370238533521618489 : Int) * 10020287079659032166389933335175506250000 = (23473202788536503001116370238533521618489 : Int) * 10020287079659032166389933335175506250000 := rfl
  have hBridge26 : ((q11EdgeS001G001082P05U ^ 2) + (q11EdgeS001G001082Y ^ 2)) = q11EdgeS001G001082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G001082P05AtanArgument_exact : q11EdgeS001G001082P05U / q11EdgeS001G001082Y = q11EdgeS001G001082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G001082P05U = N3.frac (153036061118368127317) (100101384004713102500) := rfl
  have hBridge2 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
  have hInt3 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7291555795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2916622318000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (153036061118368127317 : Int) * 40040553601885241 * (7291555795000000000 : Int) = (153036061118368127317 : Int) * 100101384004713102500 * (2916622318000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G001082P05U / q11EdgeS001G001082Y) = N3.frac (153036061118368127317) (7291555795000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G001082P05AtanArgument = N3.frac (153036061118368127317) (7291555795000000000) := rfl
  have hInt10 : (7291555795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7291555795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (153036061118368127317 : Int) * 7291555795000000000 = (153036061118368127317 : Int) * 7291555795000000000 := rfl
  have hBridge13 : (q11EdgeS001G001082P05U / q11EdgeS001G001082Y) = q11EdgeS001G001082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G001082P05LogK : Int := 1
def q11EdgeS001G001082P05LogDown : Rat := ((321960079611 : Rat) / 274877906944)
def q11EdgeS001G001082P05LogUp : Rat := ((1287840318445 : Rat) / 1099511627776)
def q11EdgeS001G001082P05LogY : Rat := ((47082172667 : Rat) / 596837986555)
theorem q11EdgeS001G001082P05LogK_exact : logRed q11EdgeS001G001082P05LogArgument = q11EdgeS001G001082P05LogK := by
  have hBridge1 : q11EdgeS001G001082P05LogArgument = N3.frac (23473202788536503001116370238533521618489) (10020287079659032166389933335175506250000) := rfl
  have hInt2 : (10020287079659032166389933335175506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-661755969145659778148895532153853957591 : Int) * 23473202788536503001116370238533521618489 + (1550208286129178277690949642520022978446 : Int) * 10020287079659032166389933335175506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G001082P05LogArgument.num = (23473202788536503001116370238533521618489 : Int) ∧ q11EdgeS001G001082P05LogArgument.den = (10020287079659032166389933335175506250000 : Nat) := N3.canonical hInt2 (-661755969145659778148895532153853957591) (1550208286129178277690949642520022978446) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 23473202788536503001116370238533521618489 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23473202788536503001116370238533521618489 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23473202788536503001116370238533521618489 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 10020287079659032166389933335175506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (10020287079659032166389933335175506250000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 10020287079659032166389933335175506250000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40081148318636128665559733340702025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23473202788536503001116370238533521618489 : Int) * 1 * (40081148318636128665559733340702025000000 : Int) = (23473202788536503001116370238533521618489 : Int) * 10020287079659032166389933335175506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G001082P05LogArgument / pow2z (2 : Int)) = N3.frac (23473202788536503001116370238533521618489) (40081148318636128665559733340702025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23473202788536503001116370238533521618489 : Int) * 3 ≤ (4 : Int) * 40081148318636128665559733340702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 89904984908935005658889822647207535144533 rfl
  have hBridge42 : (q11EdgeS001G001082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (40081148318636128665559733340702025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40081148318636128665559733340702024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (23473202788536503001116370238533521618489 : Int) * 3 < (2 : Int) * 40081148318636128665559733340702025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9742688271662748327770355965803485144532 rfl
  have hBridge46 : (q11EdgeS001G001082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (134 : Int) - 132 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G001082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G001082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23473202788536503001116370238533521618489 : Int) - (Nat.log2 10020287079659032166389933335175506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G001082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS001G001082P05LogDown_exact : rdn (q11EdgeS001G001082P05LogArgument / pow2z q11EdgeS001G001082P05LogK) = q11EdgeS001G001082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G001082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P05LogArgument = N3.frac (23473202788536503001116370238533521618489) (10020287079659032166389933335175506250000) := rfl
  have hInt10 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20040574159318064332779866670351012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23473202788536503001116370238533521618489 : Int) * 1 * (20040574159318064332779866670351012500000 : Int) = (23473202788536503001116370238533521618489 : Int) * 10020287079659032166389933335175506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P05LogArgument / pow2z q11EdgeS001G001082P05LogK) = N3.frac (23473202788536503001116370238533521618489) (20040574159318064332779866670351012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20040574159318064332779866670351012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1287840318444 : Int) * 20040574159318064332779866670351012500000 ≤ (23473202788536503001116370238533521618489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3139167343267505673963842628701897550464 rfl
  have hInt18 : (23473202788536503001116370238533521618489 : Int) * 1099511627776 < ((1287840318444 : Int)+1) * 20040574159318064332779866670351012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16901406816050558658816024041649114949535 rfl
  have hBridge19 : (rdn (q11EdgeS001G001082P05LogArgument / pow2z q11EdgeS001G001082P05LogK)) = N3.frac (1287840318444) 1099511627776 := root129_rdn_cert (1287840318444 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P05LogDown = N3.frac (321960079611) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287840318444 : Int) * 274877906944 = (321960079611 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G001082P05LogArgument / pow2z q11EdgeS001G001082P05LogK)) = q11EdgeS001G001082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P05LogUp_exact : rup (q11EdgeS001G001082P05LogArgument / pow2z q11EdgeS001G001082P05LogK) = q11EdgeS001G001082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G001082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G001082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G001082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P05LogArgument = N3.frac (23473202788536503001116370238533521618489) (10020287079659032166389933335175506250000) := rfl
  have hInt10 : (10020287079659032166389933335175506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20040574159318064332779866670351012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23473202788536503001116370238533521618489 : Int) * 1 * (20040574159318064332779866670351012500000 : Int) = (23473202788536503001116370238533521618489 : Int) * 10020287079659032166389933335175506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P05LogArgument / pow2z q11EdgeS001G001082P05LogK) = N3.frac (23473202788536503001116370238533521618489) (20040574159318064332779866670351012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20040574159318064332779866670351012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1287840318445 : Int)-1) * 20040574159318064332779866670351012500000 < (23473202788536503001116370238533521618489 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3139167343267505673963842628701897550463 rfl
  have hInt18 : (23473202788536503001116370238533521618489 : Int) * 1099511627776 ≤ (1287840318445 : Int) * 20040574159318064332779866670351012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16901406816050558658816024041649114949536 rfl
  have hBridge19 : (rup (q11EdgeS001G001082P05LogArgument / pow2z q11EdgeS001G001082P05LogK)) = N3.frac (1287840318445) 1099511627776 := root129_rup_cert (1287840318445 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G001082P05LogUp = N3.frac (1287840318445) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1287840318445 : Int) * 1099511627776 = (1287840318445 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G001082P05LogArgument / pow2z q11EdgeS001G001082P05LogK)) = q11EdgeS001G001082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G001082P05LogY_exact : logCoordinate q11EdgeS001G001082P05LogDown = q11EdgeS001G001082P05LogY := by
  have hBridge1 : q11EdgeS001G001082P05LogDown = N3.frac (321960079611) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((321960079611 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (47082172667 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G001082P05LogDown - (1 : Rat)) = N3.frac (47082172667) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((321960079611 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (596837986555 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G001082P05LogDown + (1 : Rat)) = N3.frac (596837986555) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47082172667 : Int) * 274877906944 * (596837986555 : Int) = (47082172667 : Int) * 274877906944 * (596837986555 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G001082P05LogDown - (1 : Rat)) / (q11EdgeS001G001082P05LogDown + (1 : Rat))) = N3.frac (47082172667) (596837986555) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G001082P05LogDown = ((q11EdgeS001G001082P05LogDown - (1 : Rat)) / (q11EdgeS001G001082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G001082P05LogDown = N3.frac (47082172667) (596837986555) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hInt23 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47082172667 : Int) * 596837986555 = (47082172667 : Int) * 596837986555 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G001082P05LogDown = q11EdgeS001G001082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G001082P05LogH0 : Rat := ((3982915671056195379666770266228335605363461351585311280037785200667752572326889862312702847637283537850396186669117197212 : Rat) / 3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125)
def q11EdgeS001G001082P05LogH1 : Rat := ((3733269984670692184118830676574315288085567026545733378258477941960234745408666932802839619383783 : Rat) / 11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125)
def q11EdgeS001G001082P05LogH2 : Rat := ((6292706581823991430471405079309821257912373262430696977075408821242152672 : Rat) / 31323621982829823050399986335991456742815267188079755138555778201330828125)
def q11EdgeS001G001082P05LogH3 : Rat := ((12623175961381972051266459251024494405894597655423 : Rat) / 87934451911989315806723503424985249721428643633125)
def q11EdgeS001G001082P05LogH4 : Rat := ((3938321982992696785484276 : Rat) / 35265342637307609716034475)
def q11EdgeS001G001082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P05LogP1 : Rat := ((2216730983045201892889 : Rat) / 356215582195026360768025)
def q11EdgeS001G001082P05LogP2 : Rat := ((4913896251192547161916630570894748628766321 : Rat) / 126889540998541581250683266125519840867862400625)
def q11EdgeS001G001082P05LogP3 : Rat := ((10892786067488187404523376804795403792396436176033617866052591369 : Rat) / 45200031721255155916883097165932838012720443272842359507295495240015625)
def q11EdgeS001G001082P05LogP4 : Rat := ((24146376367484168555202716283305539155027828793979170873915519538745151711302423875041 : Rat) / 16100955614820564828628938135344480574475274206689595549953048756044382590116946418588000390625)
def q11EdgeS001G001082P05LogP5 : Rat := ((53526020622072612116532707320397489365589661474579115415819395216018004577704699319924652309988679602483449 : Rat) / 5735411278229586104444740707667818816033565750074088903915067277881043654215729722419007150469533547748220875009765625)
def q11EdgeS001G001082P05LogP6 : Rat := ((118652788312064770405392590212067977574477410174388892467279476679051325631957042867192925497185611731351859863194362960093294161 : Rat) / 2043042867602472332914898767239699411450398330035020634269646393407149142843480919603566055002891645410560673910738134531465641826250244140625)
theorem q11EdgeS001G001082P05LogH6_exact : hsum (q11EdgeS001G001082P05LogY ^ 2) 6 0 = q11EdgeS001G001082P05LogH6 := by
  have hBridge1 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hInt2 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47082172667 : Int) * (47082172667 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 596837986555 * 596837986555 := rfl
  have hBridge6 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05LogY ^ 2) = (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) := pow_two q11EdgeS001G001082P05LogY
  have hBridge8 : (q11EdgeS001G001082P05LogY ^ 2) = N3.frac (2216730983045201892889) (356215582195026360768025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G001082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G001082P05LogH5_exact : hsum (q11EdgeS001G001082P05LogY ^ 2) 5 1 = q11EdgeS001G001082P05LogH5 := by
  have hBridge1 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hInt2 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47082172667 : Int) * (47082172667 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 596837986555 * 596837986555 := rfl
  have hBridge6 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05LogY ^ 2) = (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) := pow_two q11EdgeS001G001082P05LogY
  have hBridge8 : (q11EdgeS001G001082P05LogY ^ 2) = N3.frac (2216730983045201892889) (356215582195026360768025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2216730983045201892889 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 356215582195026360768025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH6)) = q11EdgeS001G001082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P05LogY ^ 2) 5 0 q11EdgeS001G001082P05LogH6 q11EdgeS001G001082P05LogH5 q11EdgeS001G001082P05LogH6_exact hBridge32
theorem q11EdgeS001G001082P05LogH4_exact : hsum (q11EdgeS001G001082P05LogY ^ 2) 4 2 = q11EdgeS001G001082P05LogH4 := by
  have hBridge1 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hInt2 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47082172667 : Int) * (47082172667 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 596837986555 * 596837986555 := rfl
  have hBridge6 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05LogY ^ 2) = (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) := pow_two q11EdgeS001G001082P05LogY
  have hBridge8 : (q11EdgeS001G001082P05LogY ^ 2) = N3.frac (2216730983045201892889) (356215582195026360768025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P05LogH4 = N3.frac (3938321982992696785484276) (35265342637307609716034475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3918371404145289968448275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2216730983045201892889 : Int) * (1 : Int) * (3918371404145289968448275 : Int) = (2216730983045201892889 : Int) * 356215582195026360768025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH5) = N3.frac (2216730983045201892889) (3918371404145289968448275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3918371404145289968448275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35265342637307609716034475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3918371404145289968448275 + (2216730983045201892889 : Int) * 9) * (35265342637307609716034475 : Int) = (3938321982992696785484276 : Int) * 9 * 3918371404145289968448275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH5)) = N3.frac (3938321982992696785484276) (35265342637307609716034475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35265342637307609716034475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35265342637307609716034475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3938321982992696785484276 : Int) * 35265342637307609716034475 = (3938321982992696785484276 : Int) * 35265342637307609716034475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH5)) = q11EdgeS001G001082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P05LogY ^ 2) 4 1 q11EdgeS001G001082P05LogH5 q11EdgeS001G001082P05LogH4 q11EdgeS001G001082P05LogH5_exact hBridge32
theorem q11EdgeS001G001082P05LogH3_exact : hsum (q11EdgeS001G001082P05LogY ^ 2) 3 3 = q11EdgeS001G001082P05LogH3 := by
  have hBridge1 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hInt2 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47082172667 : Int) * (47082172667 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 596837986555 * 596837986555 := rfl
  have hBridge6 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05LogY ^ 2) = (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) := pow_two q11EdgeS001G001082P05LogY
  have hBridge8 : (q11EdgeS001G001082P05LogY ^ 2) = N3.frac (2216730983045201892889) (356215582195026360768025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P05LogH3 = N3.frac (12623175961381972051266459251024494405894597655423) (87934451911989315806723503424985249721428643633125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P05LogH4 = N3.frac (3938321982992696785484276) (35265342637307609716034475) := rfl
  have hInt19 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35265342637307609716034475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12562064558855616543817643346426464245918377661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2216730983045201892889 : Int) * (3938321982992696785484276 : Int) * (12562064558855616543817643346426464245918377661875 : Int) = (8730200360907929635545129228290022853745713364 : Int) * 356215582195026360768025 * 35265342637307609716034475 := rfl
  have hBridge23 : ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH4) = N3.frac (8730200360907929635545129228290022853745713364) (12562064558855616543817643346426464245918377661875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12562064558855616543817643346426464245918377661875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (87934451911989315806723503424985249721428643633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12562064558855616543817643346426464245918377661875 + (8730200360907929635545129228290022853745713364 : Int) * 7) * (87934451911989315806723503424985249721428643633125 : Int) = (12623175961381972051266459251024494405894597655423 : Int) * 7 * 12562064558855616543817643346426464245918377661875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH4)) = N3.frac (12623175961381972051266459251024494405894597655423) (87934451911989315806723503424985249721428643633125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87934451911989315806723503424985249721428643633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (87934451911989315806723503424985249721428643633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12623175961381972051266459251024494405894597655423 : Int) * 87934451911989315806723503424985249721428643633125 = (12623175961381972051266459251024494405894597655423 : Int) * 87934451911989315806723503424985249721428643633125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH4)) = q11EdgeS001G001082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P05LogY ^ 2) 3 2 q11EdgeS001G001082P05LogH4 q11EdgeS001G001082P05LogH3 q11EdgeS001G001082P05LogH4_exact hBridge32
theorem q11EdgeS001G001082P05LogH2_exact : hsum (q11EdgeS001G001082P05LogY ^ 2) 2 4 = q11EdgeS001G001082P05LogH2 := by
  have hBridge1 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hInt2 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47082172667 : Int) * (47082172667 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 596837986555 * 596837986555 := rfl
  have hBridge6 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05LogY ^ 2) = (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) := pow_two q11EdgeS001G001082P05LogY
  have hBridge8 : (q11EdgeS001G001082P05LogY ^ 2) = N3.frac (2216730983045201892889) (356215582195026360768025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P05LogH2 = N3.frac (6292706581823991430471405079309821257912373262430696977075408821242152672) (31323621982829823050399986335991456742815267188079755138555778201330828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P05LogH3 = N3.frac (12623175961381972051266459251024494405894597655423) (87934451911989315806723503424985249721428643633125) := rfl
  have hInt19 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (87934451911989315806723503424985249721428643633125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (31323621982829823050399986335991456742815267188079755138555778201330828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2216730983045201892889 : Int) * (12623175961381972051266459251024494405894597655423 : Int) * (31323621982829823050399986335991456742815267188079755138555778201330828125 : Int) = (27982185258026820391407812111529909349319824814745949364253180975987047 : Int) * 356215582195026360768025 * 87934451911989315806723503424985249721428643633125 := rfl
  have hBridge23 : ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH3) = N3.frac (27982185258026820391407812111529909349319824814745949364253180975987047) (31323621982829823050399986335991456742815267188079755138555778201330828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (31323621982829823050399986335991456742815267188079755138555778201330828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (31323621982829823050399986335991456742815267188079755138555778201330828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 31323621982829823050399986335991456742815267188079755138555778201330828125 + (27982185258026820391407812111529909349319824814745949364253180975987047 : Int) * 5) * (31323621982829823050399986335991456742815267188079755138555778201330828125 : Int) = (6292706581823991430471405079309821257912373262430696977075408821242152672 : Int) * 5 * 31323621982829823050399986335991456742815267188079755138555778201330828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH3)) = N3.frac (6292706581823991430471405079309821257912373262430696977075408821242152672) (31323621982829823050399986335991456742815267188079755138555778201330828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (31323621982829823050399986335991456742815267188079755138555778201330828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (31323621982829823050399986335991456742815267188079755138555778201330828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6292706581823991430471405079309821257912373262430696977075408821242152672 : Int) * 31323621982829823050399986335991456742815267188079755138555778201330828125 = (6292706581823991430471405079309821257912373262430696977075408821242152672 : Int) * 31323621982829823050399986335991456742815267188079755138555778201330828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH3)) = q11EdgeS001G001082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P05LogY ^ 2) 2 3 q11EdgeS001G001082P05LogH3 q11EdgeS001G001082P05LogH2 q11EdgeS001G001082P05LogH3_exact hBridge32
theorem q11EdgeS001G001082P05LogH1_exact : hsum (q11EdgeS001G001082P05LogY ^ 2) 1 5 = q11EdgeS001G001082P05LogH1 := by
  have hBridge1 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hInt2 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47082172667 : Int) * (47082172667 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 596837986555 * 596837986555 := rfl
  have hBridge6 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05LogY ^ 2) = (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) := pow_two q11EdgeS001G001082P05LogY
  have hBridge8 : (q11EdgeS001G001082P05LogY ^ 2) = N3.frac (2216730983045201892889) (356215582195026360768025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P05LogH1 = N3.frac (3733269984670692184118830676574315288085567026545733378258477941960234745408666932802839619383783) (11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P05LogH2 = N3.frac (6292706581823991430471405079309821257912373262430696977075408821242152672) (31323621982829823050399986335991456742815267188079755138555778201330828125) := rfl
  have hInt19 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (31323621982829823050399986335991456742815267188079755138555778201330828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2216730983045201892889 : Int) * (6292706581823991430471405079309821257912373262430696977075408821242152672 : Int) * (11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125 : Int) = (13949237647141708705545967309740275381778684800436806219323679313982367091652310109011529149408 : Int) * 356215582195026360768025 * 31323621982829823050399986335991456742815267188079755138555778201330828125 := rfl
  have hBridge23 : ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH2) = N3.frac (13949237647141708705545967309740275381778684800436806219323679313982367091652310109011529149408) (11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125 + (13949237647141708705545967309740275381778684800436806219323679313982367091652310109011529149408 : Int) * 3) * (11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125 : Int) = (3733269984670692184118830676574315288085567026545733378258477941960234745408666932802839619383783 : Int) * 3 * 11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH2)) = N3.frac (3733269984670692184118830676574315288085567026545733378258477941960234745408666932802839619383783) (11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3733269984670692184118830676574315288085567026545733378258477941960234745408666932802839619383783 : Int) * 11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125 = (3733269984670692184118830676574315288085567026545733378258477941960234745408666932802839619383783 : Int) * 11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH2)) = q11EdgeS001G001082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P05LogY ^ 2) 1 4 q11EdgeS001G001082P05LogH2 q11EdgeS001G001082P05LogH1 q11EdgeS001G001082P05LogH2_exact hBridge32
theorem q11EdgeS001G001082P05LogH0_exact : hsum (q11EdgeS001G001082P05LogY ^ 2) 0 6 = q11EdgeS001G001082P05LogH0 := by
  have hBridge1 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hInt2 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (47082172667 : Int) * (47082172667 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 596837986555 * 596837986555 := rfl
  have hBridge6 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05LogY ^ 2) = (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) := pow_two q11EdgeS001G001082P05LogY
  have hBridge8 : (q11EdgeS001G001082P05LogY ^ 2) = N3.frac (2216730983045201892889) (356215582195026360768025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G001082P05LogH0 = N3.frac (3982915671056195379666770266228335605363461351585311280037785200667752572326889862312702847637283537850396186669117197212) (3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G001082P05LogH1 = N3.frac (3733269984670692184118830676574315288085567026545733378258477941960234745408666932802839619383783) (11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125) := rfl
  have hInt19 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2216730983045201892889 : Int) * (3733269984670692184118830676574315288085567026545733378258477941960234745408666932802839619383783 : Int) * (3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125 : Int) = (8275655243092209286564955814537165852200286783967669624643577096189319955389164676330892361896789260879120287349619087 : Int) * 356215582195026360768025 * 11157962241070651426239854127793725038111365025235889716117462787938757134951043868081484270703125 := rfl
  have hBridge23 : ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH1) = N3.frac (8275655243092209286564955814537165852200286783967669624643577096189319955389164676330892361896789260879120287349619087) (3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125 + (8275655243092209286564955814537165852200286783967669624643577096189319955389164676330892361896789260879120287349619087 : Int) * 1) * (3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125 : Int) = (3982915671056195379666770266228335605363461351585311280037785200667752572326889862312702847637283537850396186669117197212 : Int) * 1 * 3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH1)) = N3.frac (3982915671056195379666770266228335605363461351585311280037785200667752572326889862312702847637283537850396186669117197212) (3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3982915671056195379666770266228335605363461351585311280037785200667752572326889862312702847637283537850396186669117197212 : Int) * 3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125 = (3982915671056195379666770266228335605363461351585311280037785200667752572326889862312702847637283537850396186669117197212 : Int) * 3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G001082P05LogY ^ 2) * q11EdgeS001G001082P05LogH1)) = q11EdgeS001G001082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G001082P05LogY ^ 2) 0 5 q11EdgeS001G001082P05LogH1 q11EdgeS001G001082P05LogH0 q11EdgeS001G001082P05LogH1_exact hBridge32
theorem q11EdgeS001G001082P05LogP0_exact : (q11EdgeS001G001082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P05LogP0 := by
  have hBridge1 : q11EdgeS001G001082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G001082P05LogP1_exact : (q11EdgeS001G001082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P05LogP1 := by
  have hBridge1 : q11EdgeS001G001082P05LogP1 = N3.frac (2216730983045201892889) (356215582195026360768025) := rfl
  have hBridge2 : q11EdgeS001G001082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hInt4 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47082172667 : Int) * (47082172667 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 596837986555 * 596837986555 := rfl
  have hBridge8 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P05LogY ^ 2) = (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) := pow_two q11EdgeS001G001082P05LogY
  have hBridge10 : (q11EdgeS001G001082P05LogY ^ 2) = N3.frac (2216730983045201892889) (356215582195026360768025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2216730983045201892889 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 1 * 356215582195026360768025 := rfl
  have hBridge15 : (q11EdgeS001G001082P05LogP0 * (q11EdgeS001G001082P05LogY ^ 2)) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2216730983045201892889 : Int) * 356215582195026360768025 = (2216730983045201892889 : Int) * 356215582195026360768025 := rfl
  have hBridge19 : (q11EdgeS001G001082P05LogP0 * (q11EdgeS001G001082P05LogY ^ 2)) = q11EdgeS001G001082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P05LogY ^ 2) 0 q11EdgeS001G001082P05LogP0 q11EdgeS001G001082P05LogP1 q11EdgeS001G001082P05LogP0_exact hBridge19
theorem q11EdgeS001G001082P05LogP2_exact : (q11EdgeS001G001082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P05LogP2 := by
  have hBridge1 : q11EdgeS001G001082P05LogP2 = N3.frac (4913896251192547161916630570894748628766321) (126889540998541581250683266125519840867862400625) := rfl
  have hBridge2 : q11EdgeS001G001082P05LogP1 = N3.frac (2216730983045201892889) (356215582195026360768025) := rfl
  have hBridge3 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hInt4 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47082172667 : Int) * (47082172667 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 596837986555 * 596837986555 := rfl
  have hBridge8 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P05LogY ^ 2) = (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) := pow_two q11EdgeS001G001082P05LogY
  have hBridge10 : (q11EdgeS001G001082P05LogY ^ 2) = N3.frac (2216730983045201892889) (356215582195026360768025) := hBridge9.trans hBridge8
  have hInt11 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (126889540998541581250683266125519840867862400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2216730983045201892889 : Int) * (2216730983045201892889 : Int) * (126889540998541581250683266125519840867862400625 : Int) = (4913896251192547161916630570894748628766321 : Int) * 356215582195026360768025 * 356215582195026360768025 := rfl
  have hBridge15 : (q11EdgeS001G001082P05LogP1 * (q11EdgeS001G001082P05LogY ^ 2)) = N3.frac (4913896251192547161916630570894748628766321) (126889540998541581250683266125519840867862400625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (126889540998541581250683266125519840867862400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (126889540998541581250683266125519840867862400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4913896251192547161916630570894748628766321 : Int) * 126889540998541581250683266125519840867862400625 = (4913896251192547161916630570894748628766321 : Int) * 126889540998541581250683266125519840867862400625 := rfl
  have hBridge19 : (q11EdgeS001G001082P05LogP1 * (q11EdgeS001G001082P05LogY ^ 2)) = q11EdgeS001G001082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P05LogY ^ 2) 1 q11EdgeS001G001082P05LogP1 q11EdgeS001G001082P05LogP2 q11EdgeS001G001082P05LogP1_exact hBridge19
theorem q11EdgeS001G001082P05LogP3_exact : (q11EdgeS001G001082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P05LogP3 := by
  have hBridge1 : q11EdgeS001G001082P05LogP3 = N3.frac (10892786067488187404523376804795403792396436176033617866052591369) (45200031721255155916883097165932838012720443272842359507295495240015625) := rfl
  have hBridge2 : q11EdgeS001G001082P05LogP2 = N3.frac (4913896251192547161916630570894748628766321) (126889540998541581250683266125519840867862400625) := rfl
  have hBridge3 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hInt4 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47082172667 : Int) * (47082172667 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 596837986555 * 596837986555 := rfl
  have hBridge8 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P05LogY ^ 2) = (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) := pow_two q11EdgeS001G001082P05LogY
  have hBridge10 : (q11EdgeS001G001082P05LogY ^ 2) = N3.frac (2216730983045201892889) (356215582195026360768025) := hBridge9.trans hBridge8
  have hInt11 : (126889540998541581250683266125519840867862400625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45200031721255155916883097165932838012720443272842359507295495240015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4913896251192547161916630570894748628766321 : Int) * (2216730983045201892889 : Int) * (45200031721255155916883097165932838012720443272842359507295495240015625 : Int) = (10892786067488187404523376804795403792396436176033617866052591369 : Int) * 126889540998541581250683266125519840867862400625 * 356215582195026360768025 := rfl
  have hBridge15 : (q11EdgeS001G001082P05LogP2 * (q11EdgeS001G001082P05LogY ^ 2)) = N3.frac (10892786067488187404523376804795403792396436176033617866052591369) (45200031721255155916883097165932838012720443272842359507295495240015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45200031721255155916883097165932838012720443272842359507295495240015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45200031721255155916883097165932838012720443272842359507295495240015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10892786067488187404523376804795403792396436176033617866052591369 : Int) * 45200031721255155916883097165932838012720443272842359507295495240015625 = (10892786067488187404523376804795403792396436176033617866052591369 : Int) * 45200031721255155916883097165932838012720443272842359507295495240015625 := rfl
  have hBridge19 : (q11EdgeS001G001082P05LogP2 * (q11EdgeS001G001082P05LogY ^ 2)) = q11EdgeS001G001082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P05LogY ^ 2) 2 q11EdgeS001G001082P05LogP2 q11EdgeS001G001082P05LogP3 q11EdgeS001G001082P05LogP2_exact hBridge19
theorem q11EdgeS001G001082P05LogP4_exact : (q11EdgeS001G001082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P05LogP4 := by
  have hBridge1 : q11EdgeS001G001082P05LogP4 = N3.frac (24146376367484168555202716283305539155027828793979170873915519538745151711302423875041) (16100955614820564828628938135344480574475274206689595549953048756044382590116946418588000390625) := rfl
  have hBridge2 : q11EdgeS001G001082P05LogP3 = N3.frac (10892786067488187404523376804795403792396436176033617866052591369) (45200031721255155916883097165932838012720443272842359507295495240015625) := rfl
  have hBridge3 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hInt4 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47082172667 : Int) * (47082172667 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 596837986555 * 596837986555 := rfl
  have hBridge8 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P05LogY ^ 2) = (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) := pow_two q11EdgeS001G001082P05LogY
  have hBridge10 : (q11EdgeS001G001082P05LogY ^ 2) = N3.frac (2216730983045201892889) (356215582195026360768025) := hBridge9.trans hBridge8
  have hInt11 : (45200031721255155916883097165932838012720443272842359507295495240015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16100955614820564828628938135344480574475274206689595549953048756044382590116946418588000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10892786067488187404523376804795403792396436176033617866052591369 : Int) * (2216730983045201892889 : Int) * (16100955614820564828628938135344480574475274206689595549953048756044382590116946418588000390625 : Int) = (24146376367484168555202716283305539155027828793979170873915519538745151711302423875041 : Int) * 45200031721255155916883097165932838012720443272842359507295495240015625 * 356215582195026360768025 := rfl
  have hBridge15 : (q11EdgeS001G001082P05LogP3 * (q11EdgeS001G001082P05LogY ^ 2)) = N3.frac (24146376367484168555202716283305539155027828793979170873915519538745151711302423875041) (16100955614820564828628938135344480574475274206689595549953048756044382590116946418588000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16100955614820564828628938135344480574475274206689595549953048756044382590116946418588000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16100955614820564828628938135344480574475274206689595549953048756044382590116946418588000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24146376367484168555202716283305539155027828793979170873915519538745151711302423875041 : Int) * 16100955614820564828628938135344480574475274206689595549953048756044382590116946418588000390625 = (24146376367484168555202716283305539155027828793979170873915519538745151711302423875041 : Int) * 16100955614820564828628938135344480574475274206689595549953048756044382590116946418588000390625 := rfl
  have hBridge19 : (q11EdgeS001G001082P05LogP3 * (q11EdgeS001G001082P05LogY ^ 2)) = q11EdgeS001G001082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P05LogY ^ 2) 3 q11EdgeS001G001082P05LogP3 q11EdgeS001G001082P05LogP4 q11EdgeS001G001082P05LogP3_exact hBridge19
theorem q11EdgeS001G001082P05LogP5_exact : (q11EdgeS001G001082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P05LogP5 := by
  have hBridge1 : q11EdgeS001G001082P05LogP5 = N3.frac (53526020622072612116532707320397489365589661474579115415819395216018004577704699319924652309988679602483449) (5735411278229586104444740707667818816033565750074088903915067277881043654215729722419007150469533547748220875009765625) := rfl
  have hBridge2 : q11EdgeS001G001082P05LogP4 = N3.frac (24146376367484168555202716283305539155027828793979170873915519538745151711302423875041) (16100955614820564828628938135344480574475274206689595549953048756044382590116946418588000390625) := rfl
  have hBridge3 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hInt4 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47082172667 : Int) * (47082172667 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 596837986555 * 596837986555 := rfl
  have hBridge8 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P05LogY ^ 2) = (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) := pow_two q11EdgeS001G001082P05LogY
  have hBridge10 : (q11EdgeS001G001082P05LogY ^ 2) = N3.frac (2216730983045201892889) (356215582195026360768025) := hBridge9.trans hBridge8
  have hInt11 : (16100955614820564828628938135344480574475274206689595549953048756044382590116946418588000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5735411278229586104444740707667818816033565750074088903915067277881043654215729722419007150469533547748220875009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24146376367484168555202716283305539155027828793979170873915519538745151711302423875041 : Int) * (2216730983045201892889 : Int) * (5735411278229586104444740707667818816033565750074088903915067277881043654215729722419007150469533547748220875009765625 : Int) = (53526020622072612116532707320397489365589661474579115415819395216018004577704699319924652309988679602483449 : Int) * 16100955614820564828628938135344480574475274206689595549953048756044382590116946418588000390625 * 356215582195026360768025 := rfl
  have hBridge15 : (q11EdgeS001G001082P05LogP4 * (q11EdgeS001G001082P05LogY ^ 2)) = N3.frac (53526020622072612116532707320397489365589661474579115415819395216018004577704699319924652309988679602483449) (5735411278229586104444740707667818816033565750074088903915067277881043654215729722419007150469533547748220875009765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5735411278229586104444740707667818816033565750074088903915067277881043654215729722419007150469533547748220875009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5735411278229586104444740707667818816033565750074088903915067277881043654215729722419007150469533547748220875009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53526020622072612116532707320397489365589661474579115415819395216018004577704699319924652309988679602483449 : Int) * 5735411278229586104444740707667818816033565750074088903915067277881043654215729722419007150469533547748220875009765625 = (53526020622072612116532707320397489365589661474579115415819395216018004577704699319924652309988679602483449 : Int) * 5735411278229586104444740707667818816033565750074088903915067277881043654215729722419007150469533547748220875009765625 := rfl
  have hBridge19 : (q11EdgeS001G001082P05LogP4 * (q11EdgeS001G001082P05LogY ^ 2)) = q11EdgeS001G001082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P05LogY ^ 2) 4 q11EdgeS001G001082P05LogP4 q11EdgeS001G001082P05LogP5 q11EdgeS001G001082P05LogP4_exact hBridge19
theorem q11EdgeS001G001082P05LogP6_exact : (q11EdgeS001G001082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P05LogP6 := by
  have hBridge1 : q11EdgeS001G001082P05LogP6 = N3.frac (118652788312064770405392590212067977574477410174388892467279476679051325631957042867192925497185611731351859863194362960093294161) (2043042867602472332914898767239699411450398330035020634269646393407149142843480919603566055002891645410560673910738134531465641826250244140625) := rfl
  have hBridge2 : q11EdgeS001G001082P05LogP5 = N3.frac (53526020622072612116532707320397489365589661474579115415819395216018004577704699319924652309988679602483449) (5735411278229586104444740707667818816033565750074088903915067277881043654215729722419007150469533547748220875009765625) := rfl
  have hBridge3 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hInt4 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (47082172667 : Int) * (47082172667 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 596837986555 * 596837986555 := rfl
  have hBridge8 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P05LogY ^ 2) = (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) := pow_two q11EdgeS001G001082P05LogY
  have hBridge10 : (q11EdgeS001G001082P05LogY ^ 2) = N3.frac (2216730983045201892889) (356215582195026360768025) := hBridge9.trans hBridge8
  have hInt11 : (5735411278229586104444740707667818816033565750074088903915067277881043654215729722419007150469533547748220875009765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2043042867602472332914898767239699411450398330035020634269646393407149142843480919603566055002891645410560673910738134531465641826250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53526020622072612116532707320397489365589661474579115415819395216018004577704699319924652309988679602483449 : Int) * (2216730983045201892889 : Int) * (2043042867602472332914898767239699411450398330035020634269646393407149142843480919603566055002891645410560673910738134531465641826250244140625 : Int) = (118652788312064770405392590212067977574477410174388892467279476679051325631957042867192925497185611731351859863194362960093294161 : Int) * 5735411278229586104444740707667818816033565750074088903915067277881043654215729722419007150469533547748220875009765625 * 356215582195026360768025 := rfl
  have hBridge15 : (q11EdgeS001G001082P05LogP5 * (q11EdgeS001G001082P05LogY ^ 2)) = N3.frac (118652788312064770405392590212067977574477410174388892467279476679051325631957042867192925497185611731351859863194362960093294161) (2043042867602472332914898767239699411450398330035020634269646393407149142843480919603566055002891645410560673910738134531465641826250244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2043042867602472332914898767239699411450398330035020634269646393407149142843480919603566055002891645410560673910738134531465641826250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2043042867602472332914898767239699411450398330035020634269646393407149142843480919603566055002891645410560673910738134531465641826250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (118652788312064770405392590212067977574477410174388892467279476679051325631957042867192925497185611731351859863194362960093294161 : Int) * 2043042867602472332914898767239699411450398330035020634269646393407149142843480919603566055002891645410560673910738134531465641826250244140625 = (118652788312064770405392590212067977574477410174388892467279476679051325631957042867192925497185611731351859863194362960093294161 : Int) * 2043042867602472332914898767239699411450398330035020634269646393407149142843480919603566055002891645410560673910738134531465641826250244140625 := rfl
  have hBridge19 : (q11EdgeS001G001082P05LogP5 * (q11EdgeS001G001082P05LogY ^ 2)) = q11EdgeS001G001082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P05LogY ^ 2) 5 q11EdgeS001G001082P05LogP5 q11EdgeS001G001082P05LogP6 q11EdgeS001G001082P05LogP5_exact hBridge19
def q11EdgeS001G001082P05LogPositive : QI := ⟨((935956763755 : Rat) / 1099511627776), ((233989190939 : Rat) / 274877906944)⟩
theorem q11EdgeS001G001082P05LogPositive_exact : logPos q11EdgeS001G001082P05LogArgument q11EdgeS001G001082P05LogK = q11EdgeS001G001082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G001082P05LogArgument q11EdgeS001G001082P05LogK q11EdgeS001G001082P05LogDown q11EdgeS001G001082P05LogUp q11EdgeS001G001082P05LogY q11EdgeS001G001082P05LogH0 q11EdgeS001G001082P05LogP6 q11EdgeS001G001082P05LogPositive
    q11EdgeS001G001082P05LogDown_exact q11EdgeS001G001082P05LogUp_exact q11EdgeS001G001082P05LogY_exact q11EdgeS001G001082P05LogH0_exact q11EdgeS001G001082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P05LogDown = N3.frac (321960079611) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G001082P05LogUp = N3.frac (1287840318445) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G001082P05LogY = N3.frac (47082172667) (596837986555) := rfl
  have hBridge7 : q11EdgeS001G001082P05LogH0 = N3.frac (3982915671056195379666770266228335605363461351585311280037785200667752572326889862312702847637283537850396186669117197212) (3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125) := rfl
  have hBridge8 : q11EdgeS001G001082P05LogP6 = N3.frac (118652788312064770405392590212067977574477410174388892467279476679051325631957042867192925497185611731351859863194362960093294161) (2043042867602472332914898767239699411450398330035020634269646393407149142843480919603566055002891645410560673910738134531465641826250244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (321960079611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 321960079610 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G001082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (596837986555 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 596837986554 rfl
  have hInt15 : (0 : Int) * 596837986555 ≤ (47082172667 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47082172667 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G001082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2372216144318825857396208851294890234527502012164999301497693778324515539499233805241070085321630337577095352079104440290103662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47082172667 : Int) * (3982915671056195379666770266228335605363461351585311280037785200667752572326889862312702847637283537850396186669117197212 : Int) * (2372216144318825857396208851294890234527502012164999301497693778324515539499233805241070085321630337577095352079104440290103662109375 : Int) = (187524323342767965125558498596784055819746458648120819867681793102096370309128034464498531419921176515908983275113739475594475004404 : Int) * 596837986555 * 3974640015813103170380205310413798439511261064801343610413141623571563252371500697636371955275386748589517066381767578125 := rfl
  have hBridge21 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogH0) = N3.frac (187524323342767965125558498596784055819746458648120819867681793102096370309128034464498531419921176515908983275113739475594475004404) (2372216144318825857396208851294890234527502012164999301497693778324515539499233805241070085321630337577095352079104440290103662109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (2372216144318825857396208851294890234527502012164999301497693778324515539499233805241070085321630337577095352079104440290103662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2372216144318825857396208851294890234527502012164999301497693778324515539499233805241070085321630337577095352079104440290103662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (187524323342767965125558498596784055819746458648120819867681793102096370309128034464498531419921176515908983275113739475594475004404 : Int) * (2372216144318825857396208851294890234527502012164999301497693778324515539499233805241070085321630337577095352079104440290103662109375 : Int) = (375048646685535930251116997193568111639492917296241639735363586204192740618256068928997062839842353031817966550227478951188950008808 : Int) * 1 * 2372216144318825857396208851294890234527502012164999301497693778324515539499233805241070085321630337577095352079104440290103662109375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogH0)) = N3.frac (375048646685535930251116997193568111639492917296241639735363586204192740618256068928997062839842353031817966550227478951188950008808) (2372216144318825857396208851294890234527502012164999301497693778324515539499233805241070085321630337577095352079104440290103662109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2043042867602472332914898767239699411450398330035020634269646393407149142843480919603566055002891645410560673910738134531465641826250244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1219365591545413027317021834400993791793474251550836097995374786392940320757297239563752193065870234349670038950548866007616671960739988858467811279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (47082172667 : Int) * (118652788312064770405392590212067977574477410174388892467279476679051325631957042867192925497185611731351859863194362960093294161 : Int) * (1219365591545413027317021834400993791793474251550836097995374786392940320757297239563752193065870234349670038950548866007616671960739988858467811279296875 : Int) = (5586431066729632999514405520286958667303029278121560416351347968748494255159044385399898067859359794083529083410503995068181706117024897387 : Int) * 596837986555 * 2043042867602472332914898767239699411450398330035020634269646393407149142843480919603566055002891645410560673910738134531465641826250244140625 := rfl
  have hBridge31 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogP6) = N3.frac (5586431066729632999514405520286958667303029278121560416351347968748494255159044385399898067859359794083529083410503995068181706117024897387) (1219365591545413027317021834400993791793474251550836097995374786392940320757297239563752193065870234349670038950548866007616671960739988858467811279296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (596837986555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (47082172667 : Int) * (47082172667 : Int) * (356215582195026360768025 : Int) = (2216730983045201892889 : Int) * 596837986555 * 596837986555 := rfl
  have hBridge36 : (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) = N3.frac (2216730983045201892889) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G001082P05LogY ^ 2) = (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogY) := pow_two q11EdgeS001G001082P05LogY
  have hBridge38 : (q11EdgeS001G001082P05LogY ^ 2) = N3.frac (2216730983045201892889) (356215582195026360768025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 356215582195026360768025 - (2216730983045201892889 : Int) * 1) * (356215582195026360768025 : Int) = (353998851211981158875136 : Int) * 1 * 356215582195026360768025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G001082P05LogY ^ 2)) = N3.frac (353998851211981158875136) (356215582195026360768025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1219365591545413027317021834400993791793474251550836097995374786392940320757297239563752193065870234349670038950548866007616671960739988858467811279296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (356215582195026360768025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1211777474625367472672957228340854556766934344720684408103193097540300571844856751335558645796939518294546883331886446014011526623879018787635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (353998851211981158875136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (5586431066729632999514405520286958667303029278121560416351347968748494255159044385399898067859359794083529083410503995068181706117024897387 : Int) * 356215582195026360768025 * (1211777474625367472672957228340854556766934344720684408103193097540300571844856751335558645796939518294546883331886446014011526623879018787635200000000000 : Int) = (5586431066729632999514405520286958667303029278121560416351347968748494255159044385399898067859359794083529083410503995068181706117024897387 : Int) * 1219365591545413027317021834400993791793474251550836097995374786392940320757297239563752193065870234349670038950548866007616671960739988858467811279296875 * (353998851211981158875136 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogP6) / ((1 : Rat) - (q11EdgeS001G001082P05LogY ^ 2))) = N3.frac (5586431066729632999514405520286958667303029278121560416351347968748494255159044385399898067859359794083529083410503995068181706117024897387) (1211777474625367472672957228340854556766934344720684408103193097540300571844856751335558645796939518294546883331886446014011526623879018787635200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1211777474625367472672957228340854556766934344720684408103193097540300571844856751335558645796939518294546883331886446014011526623879018787635200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (605888737312683736336478614170427278383467172360342204051596548770150285922428375667779322898469759147273441665943223007005763311939509393817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (5586431066729632999514405520286958667303029278121560416351347968748494255159044385399898067859359794083529083410503995068181706117024897387 : Int) * (605888737312683736336478614170427278383467172360342204051596548770150285922428375667779322898469759147273441665943223007005763311939509393817600000000000 : Int) = (5586431066729632999514405520286958667303029278121560416351347968748494255159044385399898067859359794083529083410503995068181706117024897387 : Int) * 1 * 1211777474625367472672957228340854556766934344720684408103193097540300571844856751335558645796939518294546883331886446014011526623879018787635200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogP6) / ((1 : Rat) - (q11EdgeS001G001082P05LogY ^ 2)))) = N3.frac (5586431066729632999514405520286958667303029278121560416351347968748494255159044385399898067859359794083529083410503995068181706117024897387) (605888737312683736336478614170427278383467172360342204051596548770150285922428375667779322898469759147273441665943223007005763311939509393817600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G001082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G001082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G001082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G001082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1287840318445 : Int) * 274877906944 - (321960079611 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS001G001082P05LogUp - q11EdgeS001G001082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1287840318444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (321960079611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1287840318444 : Int) = (1 : Int) * 1099511627776 * (321960079611 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G001082P05LogUp - q11EdgeS001G001082P05LogDown) / q11EdgeS001G001082P05LogDown) = N3.frac (1) (1287840318444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2372216144318825857396208851294890234527502012164999301497693778324515539499233805241070085321630337577095352079104440290103662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (605888737312683736336478614170427278383467172360342204051596548770150285922428375667779322898469759147273441665943223007005763311939509393817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (46653432773076647697908853291122900435526972271746349711972934255301572016026984926419007863182171454340055008277628171539443775019342223323955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((375048646685535930251116997193568111639492917296241639735363586204192740618256068928997062839842353031817966550227478951188950008808 : Int) * 605888737312683736336478614170427278383467172360342204051596548770150285922428375667779322898469759147273441665943223007005763311939509393817600000000000 - (5586431066729632999514405520286958667303029278121560416351347968748494255159044385399898067859359794083529083410503995068181706117024897387 : Int) * 2372216144318825857396208851294890234527502012164999301497693778324515539499233805241070085321630337577095352079104440290103662109375) * (46653432773076647697908853291122900435526972271746349711972934255301572016026984926419007863182171454340055008277628171539443775019342223323955200000000000 : Int) = (7375932781960010088533578445154899603299219118555449731949443478370640487731318977747115893219754779628510980322234579078527808603935638825680266559134417 : Int) * 2372216144318825857396208851294890234527502012164999301497693778324515539499233805241070085321630337577095352079104440290103662109375 * 605888737312683736336478614170427278383467172360342204051596548770150285922428375667779322898469759147273441665943223007005763311939509393817600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogP6) / ((1 : Rat) - (q11EdgeS001G001082P05LogY ^ 2))))) = N3.frac (7375932781960010088533578445154899603299219118555449731949443478370640487731318977747115893219754779628510980322234579078527808603935638825680266559134417) (46653432773076647697908853291122900435526972271746349711972934255301572016026984926419007863182171454340055008277628171539443775019342223323955200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G001082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (46653432773076647697908853291122900435526972271746349711972934255301572016026984926419007863182171454340055008277628171539443775019342223323955200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (455599929424576637674891145421122074565693088591272946405985686086929414219013524672060623663888393108789599690211212612689880615423263899648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7375932781960010088533578445154899603299219118555449731949443478370640487731318977747115893219754779628510980322234579078527808603935638825680266559134417 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 46653432773076647697908853291122900435526972271746349711972934255301572016026984926419007863182171454340055008277628171539443775019342223323955200000000000) * (455599929424576637674891145421122074565693088591272946405985686086929414219013524672060623663888393108789599690211212612689880615423263899648000000000000000000000 : Int) = (387828400117783586071076209406182916734052568617190041584467620021184557434781011704665012203394424660356600269464220629067055886510517033211817932464992438400841 : Int) * 46653432773076647697908853291122900435526972271746349711972934255301572016026984926419007863182171454340055008277628171539443775019342223323955200000000000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogP6) / ((1 : Rat) - (q11EdgeS001G001082P05LogY ^ 2))))) + ((q11EdgeS001G001082P05LogK : Rat) * L2.lo)) = N3.frac (387828400117783586071076209406182916734052568617190041584467620021184557434781011704665012203394424660356600269464220629067055886510517033211817932464992438400841) (455599929424576637674891145421122074565693088591272946405985686086929414219013524672060623663888393108789599690211212612689880615423263899648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2372216144318825857396208851294890234527502012164999301497693778324515539499233805241070085321630337577095352079104440290103662109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (605888737312683736336478614170427278383467172360342204051596548770150285922428375667779322898469759147273441665943223007005763311939509393817600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9330686554615329539581770658224580087105394454349269942394586851060314403205396985283801572636434290868011001655525634307888755003868444664791040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((375048646685535930251116997193568111639492917296241639735363586204192740618256068928997062839842353031817966550227478951188950008808 : Int) * 605888737312683736336478614170427278383467172360342204051596548770150285922428375667779322898469759147273441665943223007005763311939509393817600000000000 + (5586431066729632999514405520286958667303029278121560416351347968748494255159044385399898067859359794083529083410503995068181706117024897387 : Int) * 2372216144318825857396208851294890234527502012164999301497693778324515539499233805241070085321630337577095352079104440290103662109375) * (9330686554615329539581770658224580087105394454349269942394586851060314403205396985283801572636434290868011001655525634307888755003868444664791040000000000 : Int) = (1475186556392174079783570961727364964349868662038042879691654839734951719063701249172482077211021272786192264346104688511474605243835227761684457678666403 : Int) * 2372216144318825857396208851294890234527502012164999301497693778324515539499233805241070085321630337577095352079104440290103662109375 * 605888737312683736336478614170427278383467172360342204051596548770150285922428375667779322898469759147273441665943223007005763311939509393817600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogP6) / ((1 : Rat) - (q11EdgeS001G001082P05LogY ^ 2))))) = N3.frac (1475186556392174079783570961727364964349868662038042879691654839734951719063701249172482077211021272786192264346104688511474605243835227761684457678666403) (9330686554615329539581770658224580087105394454349269942394586851060314403205396985283801572636434290868011001655525634307888755003868444664791040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (9330686554615329539581770658224580087105394454349269942394586851060314403205396985283801572636434290868011001655525634307888755003868444664791040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1287840318444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9330686554615329539581770658224580087105394454349269942394586851060314403205396985283801572636434290868011001655525634307888755003868444664791040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((1475186556392174079783570961727364964349868662038042879691654839734951719063701249172482077211021272786192264346104688511474605243835227761684457678666403 : Int) * 1287840318444 + (1 : Int) * 9330686554615329539581770658224580087105394454349269942394586851060314403205396985283801572636434290868011001655525634307888755003868444664791040000000000) * (9330686554615329539581770658224580087105394454349269942394586851060314403205396985283801572636434290868011001655525634307888755003868444664791040000000000 : Int) = (1475186556399419299878783458263994921136142283946811157846195544556850697621800070802485992169647427035081389282136734318303660657889897970544617678666403 : Int) * 9330686554615329539581770658224580087105394454349269942394586851060314403205396985283801572636434290868011001655525634307888755003868444664791040000000000 * 1287840318444 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogP6) / ((1 : Rat) - (q11EdgeS001G001082P05LogY ^ 2))))) + ((q11EdgeS001G001082P05LogUp - q11EdgeS001G001082P05LogDown) / q11EdgeS001G001082P05LogDown)) = N3.frac (1475186556399419299878783458263994921136142283946811157846195544556850697621800070802485992169647427035081389282136734318303660657889897970544617678666403) (9330686554615329539581770658224580087105394454349269942394586851060314403205396985283801572636434290868011001655525634307888755003868444664791040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G001082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (9330686554615329539581770658224580087105394454349269942394586851060314403205396985283801572636434290868011001655525634307888755003868444664791040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (455599929424576637674891145421122074565693088591272946405985686086929414219013524672060623663888393108789599690211212612689880615423263899648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((1475186556399419299878783458263994921136142283946811157846195544556850697621800070802485992169647427035081389282136734318303660657889897970544617678666403 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 9330686554615329539581770658224580087105394454349269942394586851060314403205396985283801572636434290868011001655525634307888755003868444664791040000000000) * (455599929424576637674891145421122074565693088591272946405985686086929414219013524672060623663888393108789599690211212612689880615423263899648000000000000000000000 : Int) = (387828400118145758052589805880188303941859220516308488437173295965377519838000292080842899309297836188416316811960619691248018285863949447260472870055001620269239 : Int) * 9330686554615329539581770658224580087105394454349269942394586851060314403205396985283801572636434290868011001655525634307888755003868444664791040000000000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogP6) / ((1 : Rat) - (q11EdgeS001G001082P05LogY ^ 2))))) + ((q11EdgeS001G001082P05LogUp - q11EdgeS001G001082P05LogDown) / q11EdgeS001G001082P05LogDown)) + ((q11EdgeS001G001082P05LogK : Rat) * L2.hi)) = N3.frac (387828400118145758052589805880188303941859220516308488437173295965377519838000292080842899309297836188416316811960619691248018285863949447260472870055001620269239) (455599929424576637674891145421122074565693088591272946405985686086929414219013524672060623663888393108789599690211212612689880615423263899648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (455599929424576637674891145421122074565693088591272946405985686086929414219013524672060623663888393108789599690211212612689880615423263899648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935956763755 : Int) * 455599929424576637674891145421122074565693088591272946405985686086929414219013524672060623663888393108789599690211212612689880615423263899648000000000000000000000 ≤ (387828400117783586071076209406182916734052568617190041584467620021184557434781011704665012203394424660356600269464220629067055886510517033211817932464992438400841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32911687133279146081517605763709062982217183645201977081496211284453796854627148929156977261724127651928341869258411784275484676237024666490672081640098277359616 rfl
  have hInt114 : (387828400117783586071076209406182916734052568617190041584467620021184557434781011704665012203394424660356600269464220629067055886510517033211817932464992438400841 : Int) * 1099511627776 < ((935956763755 : Int)+1) * 455599929424576637674891145421122074565693088591272946405985686086929414219013524672060623663888393108789599690211212612689880615423263899648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 422688242291297491593373539657413011583475904946070969324489474802475617364386375742903646402164265456861257820952800828414395939186239233157327918359901722640383 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogP6) / ((1 : Rat) - (q11EdgeS001G001082P05LogY ^ 2))))) + ((q11EdgeS001G001082P05LogK : Rat) * L2.lo))) = N3.frac (935956763755) 1099511627776 := root129_rdn_cert (935956763755 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (455599929424576637674891145421122074565693088591272946405985686086929414219013524672060623663888393108789599690211212612689880615423263899648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935956763756 : Int)-1) * 455599929424576637674891145421122074565693088591272946405985686086929414219013524672060623663888393108789599690211212612689880615423263899648000000000000000000000 < (387828400118145758052589805880188303941859220516308488437173295965377519838000292080842899309297836188416316811960619691248018285863949447260472870055001620269239 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431123992062152985491194965212368467262542422092563844315466037891653625933309414077378685510266562225298753346328220175618528179674825559421358152548408270782463 rfl
  have hInt118 : (387828400118145758052589805880188303941859220516308488437173295965377519838000292080842899309297836188416316811960619691248018285863949447260472870055001620269239 : Int) * 1099511627776 ≤ (935956763756 : Int) * 455599929424576637674891145421122074565693088591272946405985686086929414219013524672060623663888393108789599690211212612689880615423263899648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24475937362423652183696180208753607303150666498709102090519648195275788285704110594681938153621830883490846343882992437071352435748438340226641847451591729217536 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogP6) / ((1 : Rat) - (q11EdgeS001G001082P05LogY ^ 2))))) + ((q11EdgeS001G001082P05LogUp - q11EdgeS001G001082P05LogDown) / q11EdgeS001G001082P05LogDown)) + ((q11EdgeS001G001082P05LogK : Rat) * L2.hi))) = N3.frac (935956763756) 1099511627776 := root129_rup_cert (935956763756 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G001082P05LogPositive.lo = N3.frac (935956763755) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G001082P05LogPositive.hi = N3.frac (233989190939) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935956763755 : Int) * 1099511627776 = (935956763755 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogP6) / ((1 : Rat) - (q11EdgeS001G001082P05LogY ^ 2))))) + ((q11EdgeS001G001082P05LogK : Rat) * L2.lo))) = q11EdgeS001G001082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935956763756 : Int) * 274877906944 = (233989190939 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G001082P05LogY * q11EdgeS001G001082P05LogP6) / ((1 : Rat) - (q11EdgeS001G001082P05LogY ^ 2))))) + ((q11EdgeS001G001082P05LogUp - q11EdgeS001G001082P05LogDown) / q11EdgeS001G001082P05LogDown)) + ((q11EdgeS001G001082P05LogK : Rat) * L2.hi))) = q11EdgeS001G001082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G001082P05LogValue : QI := ⟨((935956763755 : Rat) / 1099511627776), ((233989190939 : Rat) / 274877906944)⟩
theorem q11EdgeS001G001082P05LogValue_exact : logI q11EdgeS001G001082P05LogArgument = q11EdgeS001G001082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G001082P05LogArgument q11EdgeS001G001082P05LogK q11EdgeS001G001082P05LogPositive q11EdgeS001G001082P05LogValue q11EdgeS001G001082P05LogK_exact q11EdgeS001G001082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P05LogArgument = N3.frac (23473202788536503001116370238533521618489) (10020287079659032166389933335175506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10020287079659032166389933335175506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10020287079659032166389933335175506249999 rfl
  have hInt7 : (0 : Int) * 10020287079659032166389933335175506250000 < (23473202788536503001116370238533521618489 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23473202788536503001116370238533521618488 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G001082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P05LogPositive.lo = N3.frac (935956763755) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G001082P05LogPositive.hi = N3.frac (233989190939) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G001082P05LogValue.lo = N3.frac (935956763755) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G001082P05LogValue.hi = N3.frac (233989190939) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (935956763755 : Int) * 1099511627776 = (935956763755 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G001082P05LogPositive.lo = q11EdgeS001G001082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (233989190939 : Int) * 274877906944 = (233989190939 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G001082P05LogPositive.hi = q11EdgeS001G001082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G001082P05AtanMagnitude : Rat := ((153036061118368127317 : Rat) / 7291555795000000000)
def q11EdgeS001G001082P05AtanReduced : Rat := ((7291555795000000000 : Rat) / 153036061118368127317)
def q11EdgeS001G001082P05AtanRatio : Rat := ((7291555795000000000 : Rat) / 153036061118368127317)
def q11EdgeS001G001082P05AtanDown : Rat := ((3274208021 : Rat) / 68719476736)
def q11EdgeS001G001082P05AtanUp : Rat := ((52387328337 : Rat) / 1099511627776)
def q11EdgeS001G001082P05AtanIndex : Nat := 0
theorem q11EdgeS001G001082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G001082P05AtanArgument = q11EdgeS001G001082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G001082P05AtanArgument = N3.frac (153036061118368127317) (7291555795000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7291555795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7291555794999999999 rfl
  have hInt5 : (0 : Int) * 7291555795000000000 ≤ (153036061118368127317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153036061118368127317 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G001082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G001082P05AtanMagnitude = N3.frac (153036061118368127317) (7291555795000000000) := rfl
  have hInt8 : (7291555795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7291555795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (153036061118368127317 : Int) * 7291555795000000000 = (153036061118368127317 : Int) * 7291555795000000000 := rfl
  have hBridge11 : q11EdgeS001G001082P05AtanArgument = q11EdgeS001G001082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G001082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G001082P05AtanMagnitude = q11EdgeS001G001082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G001082P05AtanMagnitude = N3.frac (153036061118368127317) (7291555795000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (7291555795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7291555794999999999 rfl
  have hInt5 : (1 : Int) * 7291555795000000000 < (153036061118368127317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145744505323368127316 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G001082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (7291555795000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (153036061118368127317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (153036061118368127317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 7291555795000000000 * (153036061118368127317 : Int) = (7291555795000000000 : Int) * 1 * (153036061118368127317 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G001082P05AtanMagnitude) = N3.frac (7291555795000000000) (153036061118368127317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G001082P05AtanReduced = N3.frac (7291555795000000000) (153036061118368127317) := rfl
  have hInt14 : (153036061118368127317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (153036061118368127317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7291555795000000000 : Int) * 153036061118368127317 = (7291555795000000000 : Int) * 153036061118368127317 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G001082P05AtanMagnitude) = q11EdgeS001G001082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G001082P05AtanIndex_exact : atIdx q11EdgeS001G001082P05AtanReduced = q11EdgeS001G001082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G001082P05AtanReduced = N3.frac (7291555795000000000) (153036061118368127317) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (153036061118368127317 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 153036061118368127316 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (7291555795000000000 : Int) * 8 < (1 : Int) * 153036061118368127317 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 94703614758368127316 rfl
  have hBridge13 : q11EdgeS001G001082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G001082P05AtanIndex]
theorem q11EdgeS001G001082P05AtanRatio_exact : (q11EdgeS001G001082P05AtanReduced - (q11EdgeS001G001082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G001082P05AtanReduced * ((q11EdgeS001G001082P05AtanIndex : Rat) / 4)) = q11EdgeS001G001082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G001082P05AtanReduced = N3.frac (7291555795000000000) (153036061118368127317) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G001082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G001082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G001082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G001082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (153036061118368127317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (153036061118368127317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((7291555795000000000 : Int) * 1 - (0 : Int) * 153036061118368127317) * (153036061118368127317 : Int) = (7291555795000000000 : Int) * 153036061118368127317 * 1 := rfl
  have hBridge16 : (q11EdgeS001G001082P05AtanReduced - ((q11EdgeS001G001082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (7291555795000000000) (153036061118368127317) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (153036061118368127317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7291555795000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 153036061118368127317 * 1 := rfl
  have hBridge22 : (q11EdgeS001G001082P05AtanReduced * ((q11EdgeS001G001082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G001082P05AtanReduced * ((q11EdgeS001G001082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (153036061118368127317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153036061118368127317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (7291555795000000000 : Int) * 1 * (153036061118368127317 : Int) = (7291555795000000000 : Int) * 153036061118368127317 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P05AtanReduced - ((q11EdgeS001G001082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P05AtanReduced * ((q11EdgeS001G001082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (7291555795000000000) (153036061118368127317) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G001082P05AtanRatio = N3.frac (7291555795000000000) (153036061118368127317) := rfl
  have hInt35 : (153036061118368127317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (153036061118368127317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (7291555795000000000 : Int) * 153036061118368127317 = (7291555795000000000 : Int) * 153036061118368127317 := rfl
  have hBridge38 : ((q11EdgeS001G001082P05AtanReduced - ((q11EdgeS001G001082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G001082P05AtanReduced * ((q11EdgeS001G001082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G001082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G001082P05AtanDown_exact : rdn q11EdgeS001G001082P05AtanRatio = q11EdgeS001G001082P05AtanDown := by
  have hBridge1 : q11EdgeS001G001082P05AtanRatio = N3.frac (7291555795000000000) (153036061118368127317) := rfl
  have hInt2 : 0 < (153036061118368127317 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (52387328336 : Int) * 153036061118368127317 ≤ (7291555795000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123861315646870245488 rfl
  have hInt4 : (7291555795000000000 : Int) * 1099511627776 < ((52387328336 : Int)+1) * 153036061118368127317 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29174745471497881828 rfl
  have hBridge5 : (rdn q11EdgeS001G001082P05AtanRatio) = N3.frac (52387328336) 1099511627776 := root129_rdn_cert (52387328336 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52387328336 : Int) * 68719476736 = (3274208021 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G001082P05AtanRatio) = q11EdgeS001G001082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G001082P05AtanUp_exact : rup q11EdgeS001G001082P05AtanRatio = q11EdgeS001G001082P05AtanUp := by
  have hBridge1 : q11EdgeS001G001082P05AtanRatio = N3.frac (7291555795000000000) (153036061118368127317) := rfl
  have hInt2 : 0 < (153036061118368127317 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((52387328337 : Int)-1) * 153036061118368127317 < (7291555795000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123861315646870245487 rfl
  have hInt4 : (7291555795000000000 : Int) * 1099511627776 ≤ (52387328337 : Int) * 153036061118368127317 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29174745471497881829 rfl
  have hBridge5 : (rup q11EdgeS001G001082P05AtanRatio) = N3.frac (52387328337) 1099511627776 := root129_rup_cert (52387328337 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G001082P05AtanUp = N3.frac (52387328337) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (52387328337 : Int) * 1099511627776 = (52387328337 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G001082P05AtanRatio) = q11EdgeS001G001082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G001082P05AtanH0 : Rat := ((1161650073465508400345526179052765852488638427177121925497489380289541539124947624981034575199321950547056925339 : Rat) / (495 * 2 ^ 360))
def q11EdgeS001G001082P05AtanH1 : Rat := ((81946744530009179398203259253955650902619289847047065219798012245008488998595019159785741 : Rat) / (495 * 2 ^ 288))
def q11EdgeS001G001082P05AtanH2 : Rat := ((10409040739791336761392003391631713069422314488036274087049690915339 : Rat) / (495 * 2 ^ 216))
def q11EdgeS001G001082P05AtanH3 : Rat := ((2203882825589511860646194148908802439467702415 : Rat) / (693 * 2 ^ 144))
def q11EdgeS001G001082P05AtanH4 : Rat := ((51849547368083070722687 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G001082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G001082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G001082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G001082P05AtanP1 : Rat := ((10720438164780736441 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G001082P05AtanP2 : Rat := ((114927794444887364372853418038305346481 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G001082P05AtanP3 : Rat := ((1232076313761046012910992639822026424914067218766847814121 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G001082P05AtanP4 : Rat := ((13208397935966282929617240619628526696857090416924814895697543685029459083361 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G001082P05AtanP5 : Rat := ((141599813328344045331728453881505083037689021634977147784196712868297695090631646654102389458201 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G001082P05AtanP6 : Rat := ((1518012042931007500800643451451837363419109352153685487989634536194013293811536587850365087361982740778155767002641 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G001082P05AtanH6_exact : hsum (-q11EdgeS001G001082P05AtanDown ^ 2) 6 0 = q11EdgeS001G001082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3274208021 : Int) * (3274208021 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10720438164780736441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05AtanDown ^ 2) = (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) := pow_two q11EdgeS001G001082P05AtanDown
  have hBridge8 : (q11EdgeS001G001082P05AtanDown ^ 2) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P05AtanDown ^ 2)) = N3.frac (-10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G001082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G001082P05AtanH5_exact : hsum (-q11EdgeS001G001082P05AtanDown ^ 2) 5 1 = q11EdgeS001G001082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3274208021 : Int) * (3274208021 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10720438164780736441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05AtanDown ^ 2) = (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) := pow_two q11EdgeS001G001082P05AtanDown
  have hBridge8 : (q11EdgeS001G001082P05AtanDown ^ 2) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P05AtanDown ^ 2)) = N3.frac (-10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10720438164780736441 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH6)) = q11EdgeS001G001082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P05AtanDown ^ 2) 5 0 q11EdgeS001G001082P05AtanH6 q11EdgeS001G001082P05AtanH5 q11EdgeS001G001082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_680fae4f9dc8cb63 : q11EdgeS001G001082P05AtanH4 = N3.frac (51849547368083070722687) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P05AtanH4_exact : hsum (-q11EdgeS001G001082P05AtanDown ^ 2) 4 2 = q11EdgeS001G001082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3274208021 : Int) * (3274208021 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10720438164780736441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05AtanDown ^ 2) = (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) := pow_two q11EdgeS001G001082P05AtanDown
  have hBridge8 : (q11EdgeS001G001082P05AtanDown ^ 2) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P05AtanDown ^ 2)) = N3.frac (-10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P05AtanH4 = N3.frac (51849547368083070722687) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_680fae4f9dc8cb63
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10720438164780736441 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-10720438164780736441 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH5) = N3.frac (-10720438164780736441) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-10720438164780736441 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51849547368083070722687 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH5)) = N3.frac (51849547368083070722687) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51849547368083070722687 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51849547368083070722687 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH5)) = q11EdgeS001G001082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P05AtanDown ^ 2) 4 1 q11EdgeS001G001082P05AtanH5 q11EdgeS001G001082P05AtanH4 q11EdgeS001G001082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3b04bec9f6b4b761 : q11EdgeS001G001082P05AtanH3 = N3.frac (2203882825589511860646194148908802439467702415) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P05AtanH3_exact : hsum (-q11EdgeS001G001082P05AtanDown ^ 2) 3 3 = q11EdgeS001G001082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3274208021 : Int) * (3274208021 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10720438164780736441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05AtanDown ^ 2) = (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) := pow_two q11EdgeS001G001082P05AtanDown
  have hBridge8 : (q11EdgeS001G001082P05AtanDown ^ 2) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P05AtanDown ^ 2)) = N3.frac (-10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P05AtanH3 = N3.frac (2203882825589511860646194148908802439467702415) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3b04bec9f6b4b761
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P05AtanH4 = N3.frac (51849547368083070722687) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_680fae4f9dc8cb63
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10720438164780736441 : Int) * (51849547368083070722687 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-555849866431404337977422869055049946336967 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH4) = N3.frac (-555849866431404337977422869055049946336967) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-555849866431404337977422869055049946336967 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2203882825589511860646194148908802439467702415 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH4)) = N3.frac (2203882825589511860646194148908802439467702415) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2203882825589511860646194148908802439467702415 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2203882825589511860646194148908802439467702415 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH4)) = q11EdgeS001G001082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P05AtanDown ^ 2) 3 2 q11EdgeS001G001082P05AtanH4 q11EdgeS001G001082P05AtanH3 q11EdgeS001G001082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_75e8b701187e47d7 : q11EdgeS001G001082P05AtanH2 = N3.frac (10409040739791336761392003391631713069422314488036274087049690915339) (((495 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P05AtanH2_exact : hsum (-q11EdgeS001G001082P05AtanDown ^ 2) 2 4 = q11EdgeS001G001082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3274208021 : Int) * (3274208021 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10720438164780736441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05AtanDown ^ 2) = (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) := pow_two q11EdgeS001G001082P05AtanDown
  have hBridge8 : (q11EdgeS001G001082P05AtanDown ^ 2) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P05AtanDown ^ 2)) = N3.frac (-10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P05AtanH2 = N3.frac (10409040739791336761392003391631713069422314488036274087049690915339) (((495 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_75e8b701187e47d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P05AtanH3 = N3.frac (2203882825589511860646194148908802439467702415) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_3b04bec9f6b4b761
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10720438164780736441 : Int) * (2203882825589511860646194148908802439467702415 : Int) * (((99 * 2 ^ 216 : Nat) : Int) : Int) = (-3375227079164944340376269810331946029659991323617585425419172145 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH3) = N3.frac (-3375227079164944340376269810331946029659991323617585425419172145) (((99 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 216 : Nat) : Int) + (-3375227079164944340376269810331946029659991323617585425419172145 : Int) * 5) * (((495 * 2 ^ 216 : Nat) : Int) : Int) = (10409040739791336761392003391631713069422314488036274087049690915339 : Int) * 5 * ((99 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH3)) = N3.frac (10409040739791336761392003391631713069422314488036274087049690915339) (((495 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (10409040739791336761392003391631713069422314488036274087049690915339 : Int) * ((495 * 2 ^ 216 : Nat) : Int) = (10409040739791336761392003391631713069422314488036274087049690915339 : Int) * ((495 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH3)) = q11EdgeS001G001082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P05AtanDown ^ 2) 2 3 q11EdgeS001G001082P05AtanH3 q11EdgeS001G001082P05AtanH2 q11EdgeS001G001082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0139d788352d94eb : q11EdgeS001G001082P05AtanH1 = N3.frac (81946744530009179398203259253955650902619289847047065219798012245008488998595019159785741) (((495 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P05AtanH1_exact : hsum (-q11EdgeS001G001082P05AtanDown ^ 2) 1 5 = q11EdgeS001G001082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3274208021 : Int) * (3274208021 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10720438164780736441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05AtanDown ^ 2) = (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) := pow_two q11EdgeS001G001082P05AtanDown
  have hBridge8 : (q11EdgeS001G001082P05AtanDown ^ 2) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P05AtanDown ^ 2)) = N3.frac (-10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P05AtanH1 = N3.frac (81946744530009179398203259253955650902619289847047065219798012245008488998595019159785741) (((495 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_0139d788352d94eb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P05AtanH2 = N3.frac (10409040739791336761392003391631713069422314488036274087049690915339) (((495 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_75e8b701187e47d7
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10720438164780736441 : Int) * (10409040739791336761392003391631713069422314488036274087049690915339 : Int) * (((495 * 2 ^ 288 : Nat) : Int) : Int) = (-111589477605616557434811690269787713955975034515308157878543942362828008472987803168499 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((495 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH2) = N3.frac (-111589477605616557434811690269787713955975034515308157878543942362828008472987803168499) (((495 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 288 : Nat) : Int) + (-111589477605616557434811690269787713955975034515308157878543942362828008472987803168499 : Int) * 3) * (((495 * 2 ^ 288 : Nat) : Int) : Int) = (81946744530009179398203259253955650902619289847047065219798012245008488998595019159785741 : Int) * 3 * ((495 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH2)) = N3.frac (81946744530009179398203259253955650902619289847047065219798012245008488998595019159785741) (((495 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (81946744530009179398203259253955650902619289847047065219798012245008488998595019159785741 : Int) * ((495 * 2 ^ 288 : Nat) : Int) = (81946744530009179398203259253955650902619289847047065219798012245008488998595019159785741 : Int) * ((495 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH2)) = q11EdgeS001G001082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P05AtanDown ^ 2) 1 4 q11EdgeS001G001082P05AtanH2 q11EdgeS001G001082P05AtanH1 q11EdgeS001G001082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d2837b248297d0cd : q11EdgeS001G001082P05AtanH0 = N3.frac (1161650073465508400345526179052765852488638427177121925497489380289541539124947624981034575199321950547056925339) (((495 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P05AtanH0_exact : hsum (-q11EdgeS001G001082P05AtanDown ^ 2) 0 6 = q11EdgeS001G001082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3274208021 : Int) * (3274208021 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10720438164780736441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G001082P05AtanDown ^ 2) = (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) := pow_two q11EdgeS001G001082P05AtanDown
  have hBridge8 : (q11EdgeS001G001082P05AtanDown ^ 2) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G001082P05AtanDown ^ 2)) = N3.frac (-10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G001082P05AtanH0 = N3.frac (1161650073465508400345526179052765852488638427177121925497489380289541539124947624981034575199321950547056925339) (((495 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d2837b248297d0cd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G001082P05AtanH1 = N3.frac (81946744530009179398203259253955650902619289847047065219798012245008488998595019159785741) (((495 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_0139d788352d94eb
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10720438164780736441 : Int) * (81946744530009179398203259253955650902619289847047065219798012245008488998595019159785741 : Int) * (((495 * 2 ^ 360 : Nat) : Int) : Int) = (-878505007539047459766716357955976062324434532496410502619650618901928306783554533496429001138557453750887781 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((495 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH1) = N3.frac (-878505007539047459766716357955976062324434532496410502619650618901928306783554533496429001138557453750887781) (((495 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 360 : Nat) : Int) + (-878505007539047459766716357955976062324434532496410502619650618901928306783554533496429001138557453750887781 : Int) * 1) * (((495 * 2 ^ 360 : Nat) : Int) : Int) = (1161650073465508400345526179052765852488638427177121925497489380289541539124947624981034575199321950547056925339 : Int) * 1 * ((495 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH1)) = N3.frac (1161650073465508400345526179052765852488638427177121925497489380289541539124947624981034575199321950547056925339) (((495 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1161650073465508400345526179052765852488638427177121925497489380289541539124947624981034575199321950547056925339 : Int) * ((495 * 2 ^ 360 : Nat) : Int) = (1161650073465508400345526179052765852488638427177121925497489380289541539124947624981034575199321950547056925339 : Int) * ((495 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G001082P05AtanDown ^ 2)) * q11EdgeS001G001082P05AtanH1)) = q11EdgeS001G001082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G001082P05AtanDown ^ 2) 0 5 q11EdgeS001G001082P05AtanH1 q11EdgeS001G001082P05AtanH0 q11EdgeS001G001082P05AtanH1_exact hBridge33
theorem q11EdgeS001G001082P05AtanP0_exact : (q11EdgeS001G001082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G001082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G001082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G001082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_bb4aa7294b84e6a6 : q11EdgeS001G001082P05AtanP1 = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P05AtanP1_exact : (q11EdgeS001G001082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G001082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G001082P05AtanP1 = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_bb4aa7294b84e6a6
  have hBridge2 : q11EdgeS001G001082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3274208021 : Int) * (3274208021 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10720438164780736441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P05AtanDown ^ 2) = (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) := pow_two q11EdgeS001G001082P05AtanDown
  have hBridge10 : (q11EdgeS001G001082P05AtanDown ^ 2) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10720438164780736441 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10720438164780736441 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P05AtanP0 * (q11EdgeS001G001082P05AtanDown ^ 2)) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10720438164780736441 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (10720438164780736441 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P05AtanP0 * (q11EdgeS001G001082P05AtanDown ^ 2)) = q11EdgeS001G001082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P05AtanDown ^ 2) 0 q11EdgeS001G001082P05AtanP0 q11EdgeS001G001082P05AtanP1 q11EdgeS001G001082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_63db13aed1438699 : q11EdgeS001G001082P05AtanP2 = N3.frac (114927794444887364372853418038305346481) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P05AtanP2_exact : (q11EdgeS001G001082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G001082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G001082P05AtanP2 = N3.frac (114927794444887364372853418038305346481) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_63db13aed1438699
  have hBridge2 : q11EdgeS001G001082P05AtanP1 = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_bb4aa7294b84e6a6
  have hBridge3 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3274208021 : Int) * (3274208021 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10720438164780736441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P05AtanDown ^ 2) = (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) := pow_two q11EdgeS001G001082P05AtanDown
  have hBridge10 : (q11EdgeS001G001082P05AtanDown ^ 2) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10720438164780736441 : Int) * (10720438164780736441 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (114927794444887364372853418038305346481 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P05AtanP1 * (q11EdgeS001G001082P05AtanDown ^ 2)) = N3.frac (114927794444887364372853418038305346481) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114927794444887364372853418038305346481 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (114927794444887364372853418038305346481 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P05AtanP1 * (q11EdgeS001G001082P05AtanDown ^ 2)) = q11EdgeS001G001082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P05AtanDown ^ 2) 1 q11EdgeS001G001082P05AtanP1 q11EdgeS001G001082P05AtanP2 q11EdgeS001G001082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_68e4290b682a8b83 : q11EdgeS001G001082P05AtanP3 = N3.frac (1232076313761046012910992639822026424914067218766847814121) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P05AtanP3_exact : (q11EdgeS001G001082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G001082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G001082P05AtanP3 = N3.frac (1232076313761046012910992639822026424914067218766847814121) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_68e4290b682a8b83
  have hBridge2 : q11EdgeS001G001082P05AtanP2 = N3.frac (114927794444887364372853418038305346481) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_63db13aed1438699
  have hBridge3 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3274208021 : Int) * (3274208021 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10720438164780736441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P05AtanDown ^ 2) = (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) := pow_two q11EdgeS001G001082P05AtanDown
  have hBridge10 : (q11EdgeS001G001082P05AtanDown ^ 2) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114927794444887364372853418038305346481 : Int) * (10720438164780736441 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (1232076313761046012910992639822026424914067218766847814121 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P05AtanP2 * (q11EdgeS001G001082P05AtanDown ^ 2)) = N3.frac (1232076313761046012910992639822026424914067218766847814121) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1232076313761046012910992639822026424914067218766847814121 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (1232076313761046012910992639822026424914067218766847814121 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P05AtanP2 * (q11EdgeS001G001082P05AtanDown ^ 2)) = q11EdgeS001G001082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P05AtanDown ^ 2) 2 q11EdgeS001G001082P05AtanP2 q11EdgeS001G001082P05AtanP3 q11EdgeS001G001082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_53b64092f5e4950a : q11EdgeS001G001082P05AtanP4 = N3.frac (13208397935966282929617240619628526696857090416924814895697543685029459083361) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P05AtanP4_exact : (q11EdgeS001G001082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G001082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G001082P05AtanP4 = N3.frac (13208397935966282929617240619628526696857090416924814895697543685029459083361) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_53b64092f5e4950a
  have hBridge2 : q11EdgeS001G001082P05AtanP3 = N3.frac (1232076313761046012910992639822026424914067218766847814121) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_68e4290b682a8b83
  have hBridge3 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3274208021 : Int) * (3274208021 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10720438164780736441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P05AtanDown ^ 2) = (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) := pow_two q11EdgeS001G001082P05AtanDown
  have hBridge10 : (q11EdgeS001G001082P05AtanDown ^ 2) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1232076313761046012910992639822026424914067218766847814121 : Int) * (10720438164780736441 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (13208397935966282929617240619628526696857090416924814895697543685029459083361 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P05AtanP3 * (q11EdgeS001G001082P05AtanDown ^ 2)) = N3.frac (13208397935966282929617240619628526696857090416924814895697543685029459083361) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13208397935966282929617240619628526696857090416924814895697543685029459083361 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (13208397935966282929617240619628526696857090416924814895697543685029459083361 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P05AtanP3 * (q11EdgeS001G001082P05AtanDown ^ 2)) = q11EdgeS001G001082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P05AtanDown ^ 2) 3 q11EdgeS001G001082P05AtanP3 q11EdgeS001G001082P05AtanP4 q11EdgeS001G001082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0cd1d0de9d1d021f : q11EdgeS001G001082P05AtanP5 = N3.frac (141599813328344045331728453881505083037689021634977147784196712868297695090631646654102389458201) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P05AtanP5_exact : (q11EdgeS001G001082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G001082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G001082P05AtanP5 = N3.frac (141599813328344045331728453881505083037689021634977147784196712868297695090631646654102389458201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_0cd1d0de9d1d021f
  have hBridge2 : q11EdgeS001G001082P05AtanP4 = N3.frac (13208397935966282929617240619628526696857090416924814895697543685029459083361) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_53b64092f5e4950a
  have hBridge3 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3274208021 : Int) * (3274208021 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10720438164780736441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P05AtanDown ^ 2) = (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) := pow_two q11EdgeS001G001082P05AtanDown
  have hBridge10 : (q11EdgeS001G001082P05AtanDown ^ 2) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13208397935966282929617240619628526696857090416924814895697543685029459083361 : Int) * (10720438164780736441 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (141599813328344045331728453881505083037689021634977147784196712868297695090631646654102389458201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P05AtanP4 * (q11EdgeS001G001082P05AtanDown ^ 2)) = N3.frac (141599813328344045331728453881505083037689021634977147784196712868297695090631646654102389458201) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (141599813328344045331728453881505083037689021634977147784196712868297695090631646654102389458201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (141599813328344045331728453881505083037689021634977147784196712868297695090631646654102389458201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P05AtanP4 * (q11EdgeS001G001082P05AtanDown ^ 2)) = q11EdgeS001G001082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P05AtanDown ^ 2) 4 q11EdgeS001G001082P05AtanP4 q11EdgeS001G001082P05AtanP5 q11EdgeS001G001082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e2d341cac502e2b2 : q11EdgeS001G001082P05AtanP6 = N3.frac (1518012042931007500800643451451837363419109352153685487989634536194013293811536587850365087361982740778155767002641) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P05AtanP6_exact : (q11EdgeS001G001082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G001082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G001082P05AtanP6 = N3.frac (1518012042931007500800643451451837363419109352153685487989634536194013293811536587850365087361982740778155767002641) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_e2d341cac502e2b2
  have hBridge2 : q11EdgeS001G001082P05AtanP5 = N3.frac (141599813328344045331728453881505083037689021634977147784196712868297695090631646654102389458201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_0cd1d0de9d1d021f
  have hBridge3 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3274208021 : Int) * (3274208021 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (10720438164780736441 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G001082P05AtanDown ^ 2) = (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanDown) := pow_two q11EdgeS001G001082P05AtanDown
  have hBridge10 : (q11EdgeS001G001082P05AtanDown ^ 2) = N3.frac (10720438164780736441) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (141599813328344045331728453881505083037689021634977147784196712868297695090631646654102389458201 : Int) * (10720438164780736441 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (1518012042931007500800643451451837363419109352153685487989634536194013293811536587850365087361982740778155767002641 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G001082P05AtanP5 * (q11EdgeS001G001082P05AtanDown ^ 2)) = N3.frac (1518012042931007500800643451451837363419109352153685487989634536194013293811536587850365087361982740778155767002641) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1518012042931007500800643451451837363419109352153685487989634536194013293811536587850365087361982740778155767002641 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (1518012042931007500800643451451837363419109352153685487989634536194013293811536587850365087361982740778155767002641 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G001082P05AtanP5 * (q11EdgeS001G001082P05AtanDown ^ 2)) = q11EdgeS001G001082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G001082P05AtanDown ^ 2) 5 q11EdgeS001G001082P05AtanP5 q11EdgeS001G001082P05AtanP6 q11EdgeS001G001082P05AtanP5_exact hBridge19
def q11EdgeS001G001082P05AtanSeries : QI := ⟨((233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517 : Rat) / (6435 * 2 ^ 468)), ((233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267 : Rat) / (6435 * 2 ^ 468))⟩
def q11EdgeS001G001082P05AtanShifted : QI := ⟨((233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517 : Rat) / (6435 * 2 ^ 468)), ((233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267 : Rat) / (6435 * 2 ^ 468))⟩
def q11EdgeS001G001082P05AtanPositive : QI := ⟨((142485161541951439185213619826915543215945743622549527725936673864429176633454178071862112385839979915591342000164652960431903017140425548745613964936173659681 : Rat) / (122737884521484375 * 2 ^ 468)), ((142485161542036517182717343578212116551070992173375632188379562426063399628209121825775036789508466461813051677784328585981580641561933689806637357732136409567 : Rat) / (122737884521484375 * 2 ^ 468))⟩
def q11EdgeS001G001082P05AtanValue : QI := ⟨((1674761086141 : Rat) / 1099511627776), ((1674761086143 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_8fbedd8420d3ad5c : q11EdgeS001G001082P05AtanSeries.lo = N3.frac (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517) (((6435 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49e82e1e8697c193 : q11EdgeS001G001082P05AtanSeries.hi = N3.frac (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267) (((6435 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P05AtanSeries_exact : atser q11EdgeS001G001082P05AtanRatio = q11EdgeS001G001082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G001082P05AtanRatio q11EdgeS001G001082P05AtanDown q11EdgeS001G001082P05AtanUp q11EdgeS001G001082P05AtanH0 q11EdgeS001G001082P05AtanP6 q11EdgeS001G001082P05AtanSeries
    q11EdgeS001G001082P05AtanDown_exact q11EdgeS001G001082P05AtanUp_exact q11EdgeS001G001082P05AtanH0_exact q11EdgeS001G001082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P05AtanDown = N3.frac (3274208021) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G001082P05AtanUp = N3.frac (52387328337) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G001082P05AtanH0 = N3.frac (1161650073465508400345526179052765852488638427177121925497489380289541539124947624981034575199321950547056925339) (((495 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_d2837b248297d0cd
  have hBridge7 : q11EdgeS001G001082P05AtanP6 = N3.frac (1518012042931007500800643451451837363419109352153685487989634536194013293811536587850365087361982740778155767002641) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_e2d341cac502e2b2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (3274208021 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3274208021 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G001082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (3274208021 : Int) * (1161650073465508400345526179052765852488638427177121925497489380289541539124947624981034575199321950547056925339 : Int) * (((495 * 2 ^ 396 : Nat) : Int) : Int) = (3803483988136006871254200986920048136453202749632156996158844144306336209815588834917803378995947604242539122888551944119 : Int) * 68719476736 * ((495 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanH0) = N3.frac (3803483988136006871254200986920048136453202749632156996158844144306336209815588834917803378995947604242539122888551944119) (((495 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3274208021 : Int) * (1518012042931007500800643451451837363419109352153685487989634536194013293811536587850365087361982740778155767002641 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4970287206939301108732630710704729990494339825497710649486960563265053138778362758274636516818969620319401393907454290383461 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanP6) = N3.frac (4970287206939301108732630710704729990494339825497710649486960563265053138778362758274636516818969620319401393907454290383461) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (4970287206939301108732630710704729990494339825497710649486960563265053138778362758274636516818969620319401393907454290383461 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (4970287206939301108732630710704729990494339825497710649486960563265053138778362758274636516818969620319401393907454290383461 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanP6) / (13 : Rat)) = N3.frac (4970287206939301108732630710704729990494339825497710649486960563265053138778362758274636516818969620319401393907454290383461) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((3803483988136006871254200986920048136453202749632156996158844144306336209815588834917803378995947604242539122888551944119 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (4970287206939301108732630710704729990494339825497710649486960563265053138778362758274636516818969620319401393907454290383461 : Int) * ((495 * 2 ^ 396 : Nat) : Int)) * (((6435 * 2 ^ 468 : Nat) : Int) : Int) = (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517 : Int) * ((495 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanH0) - ((q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanP6) / (13 : Rat))) = N3.frac (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517) (((6435 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((3803483988136006871254200986920048136453202749632156996158844144306336209815588834917803378995947604242539122888551944119 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (4970287206939301108732630710704729990494339825497710649486960563265053138778362758274636516818969620319401393907454290383461 : Int) * ((495 * 2 ^ 396 : Nat) : Int)) * (((6435 * 2 ^ 468 : Nat) : Int) : Int) = (233498788948163002433489108300579065055525024854613990604185617407645276914437554505956466207992182706870199126647247682203941118903605810712907 : Int) * ((495 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanH0) + ((q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanP6) / (13 : Rat))) = N3.frac (233498788948163002433489108300579065055525024854613990604185617407645276914437554505956466207992182706870199126647247682203941118903605810712907) (((6435 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((52387328337 : Int) * 68719476736 - (3274208021 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G001082P05AtanUp - q11EdgeS001G001082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((233498788948163002433489108300579065055525024854613990604185617407645276914437554505956466207992182706870199126647247682203941118903605810712907 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 468 : Nat) : Int)) * (((6435 * 2 ^ 468 : Nat) : Int) : Int) = (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanH0) + ((q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P05AtanUp - q11EdgeS001G001082P05AtanDown)) = N3.frac (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267) (((6435 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G001082P05AtanSeries.lo = N3.frac (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8fbedd8420d3ad5c
  have hBridge52 : q11EdgeS001G001082P05AtanSeries.hi = N3.frac (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_49e82e1e8697c193
  have hInt53 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) = (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanH0) - ((q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanP6) / (13 : Rat))) = q11EdgeS001G001082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) = (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanH0) + ((q11EdgeS001G001082P05AtanDown * q11EdgeS001G001082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G001082P05AtanUp - q11EdgeS001G001082P05AtanDown)) = q11EdgeS001G001082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_401751104cb65b22 : q11EdgeS001G001082P05AtanShifted.lo = N3.frac (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517) (((6435 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9aaacdab89eb8da3 : q11EdgeS001G001082P05AtanShifted.hi = N3.frac (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267) (((6435 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P05AtanShifted_exact : atanS q11EdgeS001G001082P05AtanReduced = q11EdgeS001G001082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G001082P05AtanReduced q11EdgeS001G001082P05AtanRatio q11EdgeS001G001082P05AtanIndex q11EdgeS001G001082P05AtanSeries q11EdgeS001G001082P05AtanShifted
    q11EdgeS001G001082P05AtanIndex_exact q11EdgeS001G001082P05AtanRatio_exact q11EdgeS001G001082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P05AtanSeries.lo = N3.frac (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8fbedd8420d3ad5c
  have hBridge5 : q11EdgeS001G001082P05AtanSeries.hi = N3.frac (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_49e82e1e8697c193
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) + (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517 : Int) * 1) * (((6435 * 2 ^ 468 : Nat) : Int) : Int) = (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517 : Int) * 1 * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G001082P05AtanSeries.lo) = N3.frac (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517) (((6435 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) + (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267 : Int) * 1) * (((6435 * 2 ^ 468 : Nat) : Int) : Int) = (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267 : Int) * 1 * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G001082P05AtanSeries.hi) = N3.frac (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267) (((6435 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G001082P05AtanShifted.lo = N3.frac (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_401751104cb65b22
  have hBridge17 : q11EdgeS001G001082P05AtanShifted.hi = N3.frac (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9aaacdab89eb8da3
  have hInt18 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) = (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G001082P05AtanSeries.lo) = q11EdgeS001G001082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) = (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G001082P05AtanSeries.hi) = q11EdgeS001G001082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G001082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f5bf534d6da7ef6a : q11EdgeS001G001082P05AtanPositive.lo = N3.frac (142485161541951439185213619826915543215945743622549527725936673864429176633454178071862112385839979915591342000164652960431903017140425548745613964936173659681) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9c7ba2849b2ed9e : q11EdgeS001G001082P05AtanPositive.hi = N3.frac (142485161542036517182717343578212116551070992173375632188379562426063399628209121825775036789508466461813051677784328585981580641561933689806637357732136409567) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G001082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G001082P05AtanPositive_exact : atanP q11EdgeS001G001082P05AtanMagnitude = q11EdgeS001G001082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G001082P05AtanMagnitude q11EdgeS001G001082P05AtanReduced q11EdgeS001G001082P05AtanShifted q11EdgeS001G001082P05AtanPositive
    q11EdgeS001G001082P05AtanReduced_exact q11EdgeS001G001082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P05AtanMagnitude = N3.frac (153036061118368127317) (7291555795000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7291555795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7291555794999999999 rfl
  have hInt7 : (1 : Int) * 7291555795000000000 < (153036061118368127317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145744505323368127316 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G001082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G001082P05AtanShifted.lo = N3.frac (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_401751104cb65b22
  have hBridge24 : q11EdgeS001G001082P05AtanShifted.hi = N3.frac (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267) (((6435 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9aaacdab89eb8da3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) - (233498788952623534803905969205925838874265210762517358749196462322950785939751326534888766429057741532690233672911425792838099115083467987112267 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 468 : Nat) : Int) : Int) = (142485161541951439185213619826915543215945743622549527725936673864429176633454178071862112385839979915591342000164652960431903017140425548745613964936173659681 : Int) * 100000000000000000000 * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P05AtanShifted.hi) = N3.frac (142485161541951439185213619826915543215945743622549527725936673864429176633454178071862112385839979915591342000164652960431903017140425548745613964936173659681) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 468 : Nat) : Int) - (233498788948162997512904773430670967410220621256931300014789190164911733922346596873553858817413052014980047475867323565996561150523858331086517 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 468 : Nat) : Int) : Int) = (142485161542036517182717343578212116551070992173375632188379562426063399628209121825775036789508466461813051677784328585981580641561933689806637357732136409567 : Int) * 200000000000000000000 * ((6435 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P05AtanShifted.lo) = N3.frac (142485161542036517182717343578212116551070992173375632188379562426063399628209121825775036789508466461813051677784328585981580641561933689806637357732136409567) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G001082P05AtanPositive.lo = N3.frac (142485161541951439185213619826915543215945743622549527725936673864429176633454178071862112385839979915591342000164652960431903017140425548745613964936173659681) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f5bf534d6da7ef6a
  have hBridge46 : q11EdgeS001G001082P05AtanPositive.hi = N3.frac (142485161542036517182717343578212116551070992173375632188379562426063399628209121825775036789508466461813051677784328585981580641561933689806637357732136409567) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9c7ba2849b2ed9e
  have hInt47 : (((122737884521484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (142485161541951439185213619826915543215945743622549527725936673864429176633454178071862112385839979915591342000164652960431903017140425548745613964936173659681 : Int) * ((122737884521484375 * 2 ^ 468 : Nat) : Int) = (142485161541951439185213619826915543215945743622549527725936673864429176633454178071862112385839979915591342000164652960431903017140425548745613964936173659681 : Int) * ((122737884521484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G001082P05AtanShifted.hi) = q11EdgeS001G001082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (142485161542036517182717343578212116551070992173375632188379562426063399628209121825775036789508466461813051677784328585981580641561933689806637357732136409567 : Int) * ((122737884521484375 * 2 ^ 468 : Nat) : Int) = (142485161542036517182717343578212116551070992173375632188379562426063399628209121825775036789508466461813051677784328585981580641561933689806637357732136409567 : Int) * ((122737884521484375 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G001082P05AtanShifted.lo) = q11EdgeS001G001082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G001082P05AtanValue_exact : atanI q11EdgeS001G001082P05AtanArgument = q11EdgeS001G001082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G001082P05AtanArgument q11EdgeS001G001082P05AtanMagnitude q11EdgeS001G001082P05AtanPositive q11EdgeS001G001082P05AtanValue
    q11EdgeS001G001082P05AtanMagnitude_exact q11EdgeS001G001082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P05AtanArgument = N3.frac (153036061118368127317) (7291555795000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (7291555795000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7291555794999999999 rfl
  have hInt7 : (0 : Int) * 7291555795000000000 ≤ (153036061118368127317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153036061118368127317 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G001082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G001082P05AtanPositive.lo = N3.frac (142485161541951439185213619826915543215945743622549527725936673864429176633454178071862112385839979915591342000164652960431903017140425548745613964936173659681) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f5bf534d6da7ef6a
  have hBridge10 : q11EdgeS001G001082P05AtanPositive.hi = N3.frac (142485161542036517182717343578212116551070992173375632188379562426063399628209121825775036789508466461813051677784328585981580641561933689806637357732136409567) (((122737884521484375 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_e9c7ba2849b2ed9e
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1674761086141 : Int) * ((122737884521484375 * 2 ^ 468 : Nat) : Int) ≤ (142485161541951439185213619826915543215945743622549527725936673864429176633454178071862112385839979915591342000164652960431903017140425548745613964936173659681 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 88757931353189987287063503949931167138587002146436921489113677922943977490630266999012270780308363084150323904901012610626938896211728292289688500871370899456 rfl
  have hInt13 : (142485161541951439185213619826915543215945743622549527725936673864429176633454178071862112385839979915591342000164652960431903017140425548745613964936173659681 : Int) * 1099511627776 < ((1674761086141 : Int)+1) * ((122737884521484375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4786212463654619526634470125255016432726640974020912869114110711604298889564045733068517446553007803519812625825444489418964333390977934910311499128629100543 rfl
  have hBridge14 : (rdn q11EdgeS001G001082P05AtanPositive.lo) = N3.frac (1674761086141) 1099511627776 := root129_rdn_cert (1674761086141 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1674761086143 : Int)-1) * ((122737884521484375 * 2 ^ 468 : Nat) : Int) < (142485161542036517182717343578212116551070992173375632188379562426063399628209121825775036789508466461813051677784328585981580641561933689806637357732136409567 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 88758035059587146882893868109264174522668546039576946968701716960373418198559434708903230864035262425781931467411655090318222189450676426592923469088389332991 rfl
  have hInt17 : (142485161542036517182717343578212116551070992173375632188379562426063399628209121825775036789508466461813051677784328585981580641561933689806637357732136409567 : Int) * 1099511627776 ≤ (1674761086143 : Int) * ((122737884521484375 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4786108757257459930804105965922009048645097080880887389526071674174858181634878023177557362826108461888205063314802009727681040152029800607076530911610667008 rfl
  have hBridge18 : (rup q11EdgeS001G001082P05AtanPositive.hi) = N3.frac (1674761086143) 1099511627776 := root129_rup_cert (1674761086143 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G001082P05AtanValue.lo = N3.frac (1674761086141) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G001082P05AtanValue.hi = N3.frac (1674761086143) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1674761086141 : Int) * 1099511627776 = (1674761086141 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G001082P05AtanPositive.lo) = q11EdgeS001G001082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1674761086143 : Int) * 1099511627776 = (1674761086143 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G001082P05AtanPositive.hi) = q11EdgeS001G001082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G001082P05 : EV := ⟨⟨((-843502288747 : Rat) / 1099511627776), ((-421751144373 : Rat) / 549755813888)⟩, ⟨((935956763755 : Rat) / 2199023255552), ((233989190939 : Rat) / 549755813888)⟩, ⟨((1674761086141 : Rat) / 1099511627776), ((1674761086143 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G001082P05AtU_exact : edge q11EdgeS001G001082P05U q11EdgeS001G001082Y = q11EdgeS001G001082P05 := by
  refine q11Edge082_exact q11EdgeS001G001082P05U q11EdgeS001G001082Y q11EdgeS001G001082P05LogArgument q11EdgeS001G001082P05AtanArgument q11EdgeS001G001082P05LogValue q11EdgeS001G001082P05AtanValue q11EdgeS001G001082P05
    q11EdgeS001G001082P05LogArgument_exact q11EdgeS001G001082P05AtanArgument_exact q11EdgeS001G001082P05LogValue_exact q11EdgeS001G001082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G001082P05U = N3.frac (153036061118368127317) (100101384004713102500) := rfl
  have hBridge5 : q11EdgeS001G001082Y = N3.frac (2916622318000000) (40040553601885241) := rfl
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
  have hInt17 : 0 < (100101384004713102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100101384004713102499 rfl
  have hInt18 : (0 : Int) * 100101384004713102500 ≤ (153036061118368127317 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 153036061118368127317 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G001082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40040553601885241 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40040553601885240 rfl
  have hInt22 : (0 : Int) * 40040553601885241 ≤ (2916622318000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2916622318000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G001082P05LogValue.lo = N3.frac (935956763755) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G001082P05LogValue.hi = N3.frac (233989190939) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (935956763755 : Int) * (2199023255552 : Int) = (935956763755 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P05LogValue.lo) = N3.frac (935956763755) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (233989190939 : Int) * (549755813888 : Int) = (233989190939 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P05LogValue.hi) = N3.frac (233989190939) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G001082P05AtanValue.lo = N3.frac (1674761086141) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G001082P05AtanValue.hi = N3.frac (1674761086143) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((935956763755 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1263066491797 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1263066491797) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (153036061118368127317 : Int) * (-1263066491797 : Int) * (220125271339305105971300270080000 : Int) = (-193294720835208506927863832118649 : Int) * 100101384004713102500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P05LogValue.lo) - (1 : Rat))) = N3.frac (-193294720835208506927863832118649) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2916622318000000 : Int) * (1674761086141 : Int) * (343945736467664228080156672 : Int) = (38161293446537196053421875 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G001082Y * q11EdgeS001G001082P05AtanValue.lo) = N3.frac (38161293446537196053421875) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (220125271339305105971300270080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-193294720835208506927863832118649 : Int) * 343945736467664228080156672 + (38161293446537196053421875 : Int) * 220125271339305105971300270080000) * (220125271339305105971300270080000 : Int) = (-168871493029424701453673832118649 : Int) * 220125271339305105971300270080000 * 343945736467664228080156672 := rfl
  have hBridge57 : ((q11EdgeS001G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P05AtanValue.lo)) = N3.frac (-168871493029424701453673832118649) (220125271339305105971300270080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((233989190939 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-315766622949 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P05LogValue.hi) - (1 : Rat)) = N3.frac (-315766622949) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (100101384004713102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55031317834826276492825067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (153036061118368127317 : Int) * (-315766622949 : Int) * (55031317834826276492825067520000 : Int) = (-48323680208763867716686365997833 : Int) * 100101384004713102500 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P05LogValue.hi) - (1 : Rat))) = N3.frac (-48323680208763867716686365997833) (55031317834826276492825067520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40040553601885241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2916622318000000 : Int) * (1674761086143 : Int) * (343945736467664228080156672 : Int) = (38161293446582768277140625 : Int) * 40040553601885241 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G001082Y * q11EdgeS001G001082P05AtanValue.hi) = N3.frac (38161293446582768277140625) (343945736467664228080156672) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55031317834826276492825067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (343945736467664228080156672 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55031317834826276492825067520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-48323680208763867716686365997833 : Int) * 343945736467664228080156672 + (38161293446582768277140625 : Int) * 55031317834826276492825067520000) * (55031317834826276492825067520000 : Int) = (-42217873257310624792343865997833 : Int) * 55031317834826276492825067520000 * 343945736467664228080156672 := rfl
  have hBridge77 : ((q11EdgeS001G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P05AtanValue.hi)) = N3.frac (-42217873257310624792343865997833) (55031317834826276492825067520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (220125271339305105971300270080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-843502288747 : Int) * 220125271339305105971300270080000 ≤ (-168871493029424701453673832118649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12067947183405699907732033765376 rfl
  have hInt80 : (-168871493029424701453673832118649 : Int) * 1099511627776 < ((-843502288747 : Int)+1) * 220125271339305105971300270080000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208057324155899406063568236314623 rfl
  have hBridge81 : (rdn ((q11EdgeS001G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P05AtanValue.lo))) = N3.frac (-843502288747) 1099511627776 := root129_rdn_cert (-843502288747 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55031317834826276492825067520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-843502288746 : Int)-1) * 55031317834826276492825067520000 < (-42217873257310624792343865997833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53100369344202491408630878830591 rfl
  have hInt84 : (-42217873257310624792343865997833 : Int) * 1099511627776 ≤ (-843502288746 : Int) * 55031317834826276492825067520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1930948490623785084194188689408 rfl
  have hBridge85 : (rup ((q11EdgeS001G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P05AtanValue.hi))) = N3.frac (-843502288746) 1099511627776 := root129_rup_cert (-843502288746 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G001082P05.g.lo = N3.frac (-843502288747) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-843502288747 : Int) * 1099511627776 = (-843502288747 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P05AtanValue.lo))) = q11EdgeS001G001082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G001082P05.g.hi = N3.frac (-421751144373) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-843502288746 : Int) * 549755813888 = (-421751144373 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G001082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G001082Y * q11EdgeS001G001082P05AtanValue.hi))) = q11EdgeS001G001082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G001082P05.l.lo = N3.frac (935956763755) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (935956763755 : Int) * 2199023255552 = (935956763755 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P05LogValue.lo) = q11EdgeS001G001082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G001082P05.l.hi = N3.frac (233989190939) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (233989190939 : Int) * 549755813888 = (233989190939 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G001082P05LogValue.hi) = q11EdgeS001G001082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G001082P05.a.lo = N3.frac (1674761086141) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1674761086141 : Int) * 1099511627776 = (1674761086141 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G001082P05AtanValue.lo = q11EdgeS001G001082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G001082P05.a.hi = N3.frac (1674761086143) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1674761086143 : Int) * 1099511627776 = (1674761086143 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G001082P05AtanValue.hi = q11EdgeS001G001082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G001082P05_exact : edge (q11EdgeS001G001082X - pinnedEdge 5) q11EdgeS001G001082Y = q11EdgeS001G001082P05 := by
  rw [q11EdgeS001G001082P05U_exact]
  exact q11EdgeS001G001082P05AtU_exact

end Li2Lean.P0.Q11Data
end
