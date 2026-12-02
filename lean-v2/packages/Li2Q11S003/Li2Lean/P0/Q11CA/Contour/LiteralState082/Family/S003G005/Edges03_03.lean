/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G005.Coordinates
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
def q11EdgeS003G005082P03U : Rat := ((22177160117680365591 : Rat) / 12616537515892201250)
def q11EdgeS003G005082P03LogArgument : Rat := ((499465610723861264177934065631416779281 : Rat) / 159177018889915356308905810570501562500)
def q11EdgeS003G005082P03AtanArgument : Rat := ((7392386705893455197 : Rat) / 921302208750000000)
theorem q11EdgeS003G005082P03U_exact : q11EdgeS003G005082X - pinnedEdge 3 = q11EdgeS003G005082P03U := by
  have hBridge1 : q11EdgeS003G005082X = N3.frac (120249984260451965489) (50466150063568805000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50466150063568805000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12616537515892201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120249984260451965489 : Int) * 32 - (20 : Int) * 50466150063568805000) * (12616537515892201250 : Int) = (22177160117680365591 : Int) * 50466150063568805000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G005082X - pinnedEdge 3) = N3.frac (22177160117680365591) (12616537515892201250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G005082P03U = N3.frac (22177160117680365591) (12616537515892201250) := rfl
  have hInt9 : (12616537515892201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12616537515892201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (22177160117680365591 : Int) * 12616537515892201250 = (22177160117680365591 : Int) * 12616537515892201250 := rfl
  have hBridge12 : (q11EdgeS003G005082X - pinnedEdge 3) = q11EdgeS003G005082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G005082P03LogArgument_exact : q11EdgeS003G005082P03U ^ 2 + q11EdgeS003G005082Y ^ 2 = q11EdgeS003G005082P03LogArgument := by
  have hBridge1 : q11EdgeS003G005082P03U = N3.frac (22177160117680365591) (12616537515892201250) := rfl
  have hInt2 : (12616537515892201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (12616537515892201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (159177018889915356308905810570501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22177160117680365591 : Int) * (22177160117680365591 : Int) * (159177018889915356308905810570501562500 : Int) = (491826430885232606988871565631416779281 : Int) * 12616537515892201250 * 12616537515892201250 := rfl
  have hBridge6 : (q11EdgeS003G005082P03U * q11EdgeS003G005082P03U) = N3.frac (491826430885232606988871565631416779281) (159177018889915356308905810570501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03U ^ 2) = (q11EdgeS003G005082P03U * q11EdgeS003G005082P03U) := pow_two q11EdgeS003G005082P03U
  have hBridge8 : (q11EdgeS003G005082P03U ^ 2) = N3.frac (491826430885232606988871565631416779281) (159177018889915356308905810570501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt10 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101873292089545828037699718765121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2211125301000000 : Int) * (2211125301000000 : Int) * (101873292089545828037699718765121 : Int) = (4889075096722340601000000000000 : Int) * 10093230012713761 * 10093230012713761 := rfl
  have hBridge14 : (q11EdgeS003G005082Y * q11EdgeS003G005082Y) = N3.frac (4889075096722340601000000000000) (101873292089545828037699718765121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G005082Y ^ 2) = (q11EdgeS003G005082Y * q11EdgeS003G005082Y) := pow_two q11EdgeS003G005082Y
  have hBridge16 : (q11EdgeS003G005082Y ^ 2) = N3.frac (4889075096722340601000000000000) (101873292089545828037699718765121) := hBridge15.trans hBridge14
  have hInt17 : (159177018889915356308905810570501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101873292089545828037699718765121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159177018889915356308905810570501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((491826430885232606988871565631416779281 : Int) * 101873292089545828037699718765121 + (4889075096722340601000000000000 : Int) * 159177018889915356308905810570501562500) * (159177018889915356308905810570501562500 : Int) = (499465610723861264177934065631416779281 : Int) * 159177018889915356308905810570501562500 * 101873292089545828037699718765121 := rfl
  have hBridge21 : ((q11EdgeS003G005082P03U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = N3.frac (499465610723861264177934065631416779281) (159177018889915356308905810570501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G005082P03LogArgument = N3.frac (499465610723861264177934065631416779281) (159177018889915356308905810570501562500) := rfl
  have hInt23 : (159177018889915356308905810570501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (159177018889915356308905810570501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (499465610723861264177934065631416779281 : Int) * 159177018889915356308905810570501562500 = (499465610723861264177934065631416779281 : Int) * 159177018889915356308905810570501562500 := rfl
  have hBridge26 : ((q11EdgeS003G005082P03U ^ 2) + (q11EdgeS003G005082Y ^ 2)) = q11EdgeS003G005082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G005082P03AtanArgument_exact : q11EdgeS003G005082P03U / q11EdgeS003G005082Y = q11EdgeS003G005082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G005082P03U = N3.frac (22177160117680365591) (12616537515892201250) := rfl
  have hBridge2 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
  have hInt3 : (12616537515892201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921302208750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2211125301000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22177160117680365591 : Int) * 10093230012713761 * (921302208750000000 : Int) = (7392386705893455197 : Int) * 12616537515892201250 * (2211125301000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G005082P03U / q11EdgeS003G005082Y) = N3.frac (7392386705893455197) (921302208750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G005082P03AtanArgument = N3.frac (7392386705893455197) (921302208750000000) := rfl
  have hInt10 : (921302208750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (921302208750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7392386705893455197 : Int) * 921302208750000000 = (7392386705893455197 : Int) * 921302208750000000 := rfl
  have hBridge13 : (q11EdgeS003G005082P03U / q11EdgeS003G005082Y) = q11EdgeS003G005082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G005082P03LogK : Int := 2
def q11EdgeS003G005082P03LogDown : Rat := ((862511828803 : Rat) / 1099511627776)
def q11EdgeS003G005082P03LogUp : Rat := ((215627957201 : Rat) / 274877906944)
def q11EdgeS003G005082P03LogY : Rat := ((-236999798973 : Rat) / 1962023456579)
theorem q11EdgeS003G005082P03LogK_exact : logRed q11EdgeS003G005082P03LogArgument = q11EdgeS003G005082P03LogK := by
  have hBridge1 : q11EdgeS003G005082P03LogArgument = N3.frac (499465610723861264177934065631416779281) (159177018889915356308905810570501562500) := rfl
  have hInt2 : (159177018889915356308905810570501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (4743734624272762626019549647299484621 : Int) * 499465610723861264177934065631416779281 + (-14884889337341589947248549047539846087 : Int) * 159177018889915356308905810570501562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G005082P03LogArgument.num = (499465610723861264177934065631416779281 : Int) ∧ q11EdgeS003G005082P03LogArgument.den = (159177018889915356308905810570501562500 : Nat) := N3.canonical hInt2 (4743734624272762626019549647299484621) (-14884889337341589947248549047539846087) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 499465610723861264177934065631416779281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (499465610723861264177934065631416779281 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 499465610723861264177934065631416779281 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 126 ≤ 159177018889915356308905810570501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (159177018889915356308905810570501562500 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 159177018889915356308905810570501562500 = 126 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (159177018889915356308905810570501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (499465610723861264177934065631416779281 : Int) * 1 * (636708075559661425235623242282006250000 : Int) = (499465610723861264177934065631416779281 : Int) * 159177018889915356308905810570501562500 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G005082P03LogArgument / pow2z (2 : Int)) = N3.frac (499465610723861264177934065631416779281) (636708075559661425235623242282006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (636708075559661425235623242282006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636708075559661425235623242282006249999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (499465610723861264177934065631416779281 : Int) * 3 ≤ (4 : Int) * 636708075559661425235623242282006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1048435470067061908408690772233774662157 rfl
  have hBridge42 : (q11EdgeS003G005082P03LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (636708075559661425235623242282006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 636708075559661425235623242282006249999 rfl
  have hInt45 : (2 : Int) * 636708075559661425235623242282006250000 ≤ (499465610723861264177934065631416779281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224980681052260942062555712330237837843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G005082P03LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 126 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G005082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G005082P03LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 499465610723861264177934065631416779281 : Int) - (Nat.log2 159177018889915356308905810570501562500 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G005082P03LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G005082P03LogDown_exact : rdn (q11EdgeS003G005082P03LogArgument / pow2z q11EdgeS003G005082P03LogK) = q11EdgeS003G005082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G005082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P03LogArgument = N3.frac (499465610723861264177934065631416779281) (159177018889915356308905810570501562500) := rfl
  have hInt10 : (159177018889915356308905810570501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (499465610723861264177934065631416779281 : Int) * 1 * (636708075559661425235623242282006250000 : Int) = (499465610723861264177934065631416779281 : Int) * 159177018889915356308905810570501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P03LogArgument / pow2z q11EdgeS003G005082P03LogK) = N3.frac (499465610723861264177934065631416779281) (636708075559661425235623242282006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (636708075559661425235623242282006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (862511828803 : Int) * 636708075559661425235623242282006250000 ≤ (499465610723861264177934065631416779281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 524376604802585119055114484955602159056 rfl
  have hInt18 : (499465610723861264177934065631416779281 : Int) * 1099511627776 < ((862511828803 : Int)+1) * 636708075559661425235623242282006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112331470757076306180508757326404090943 rfl
  have hBridge19 : (rdn (q11EdgeS003G005082P03LogArgument / pow2z q11EdgeS003G005082P03LogK)) = N3.frac (862511828803) 1099511627776 := root129_rdn_cert (862511828803 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P03LogDown = N3.frac (862511828803) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (862511828803 : Int) * 1099511627776 = (862511828803 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G005082P03LogArgument / pow2z q11EdgeS003G005082P03LogK)) = q11EdgeS003G005082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P03LogUp_exact : rup (q11EdgeS003G005082P03LogArgument / pow2z q11EdgeS003G005082P03LogK) = q11EdgeS003G005082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G005082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G005082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G005082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P03LogArgument = N3.frac (499465610723861264177934065631416779281) (159177018889915356308905810570501562500) := rfl
  have hInt10 : (159177018889915356308905810570501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (636708075559661425235623242282006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (499465610723861264177934065631416779281 : Int) * 1 * (636708075559661425235623242282006250000 : Int) = (499465610723861264177934065631416779281 : Int) * 159177018889915356308905810570501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P03LogArgument / pow2z q11EdgeS003G005082P03LogK) = N3.frac (499465610723861264177934065631416779281) (636708075559661425235623242282006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (636708075559661425235623242282006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((862511828804 : Int)-1) * 636708075559661425235623242282006250000 < (499465610723861264177934065631416779281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 524376604802585119055114484955602159055 rfl
  have hInt18 : (499465610723861264177934065631416779281 : Int) * 1099511627776 ≤ (862511828804 : Int) * 636708075559661425235623242282006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112331470757076306180508757326404090944 rfl
  have hBridge19 : (rup (q11EdgeS003G005082P03LogArgument / pow2z q11EdgeS003G005082P03LogK)) = N3.frac (862511828804) 1099511627776 := root129_rup_cert (862511828804 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G005082P03LogUp = N3.frac (215627957201) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (862511828804 : Int) * 274877906944 = (215627957201 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G005082P03LogArgument / pow2z q11EdgeS003G005082P03LogK)) = q11EdgeS003G005082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G005082P03LogY_exact : logCoordinate q11EdgeS003G005082P03LogDown = q11EdgeS003G005082P03LogY := by
  have hBridge1 : q11EdgeS003G005082P03LogDown = N3.frac (862511828803) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((862511828803 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-236999798973 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G005082P03LogDown - (1 : Rat)) = N3.frac (-236999798973) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((862511828803 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1962023456579 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G005082P03LogDown + (1 : Rat)) = N3.frac (1962023456579) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-236999798973 : Int) * 1099511627776 * (1962023456579 : Int) = (-236999798973 : Int) * 1099511627776 * (1962023456579 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G005082P03LogDown - (1 : Rat)) / (q11EdgeS003G005082P03LogDown + (1 : Rat))) = N3.frac (-236999798973) (1962023456579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G005082P03LogDown = ((q11EdgeS003G005082P03LogDown - (1 : Rat)) / (q11EdgeS003G005082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G005082P03LogDown = N3.frac (-236999798973) (1962023456579) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hInt23 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-236999798973 : Int) * 1962023456579 = (-236999798973 : Int) * 1962023456579 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G005082P03LogDown = q11EdgeS003G005082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G005082P03LogH0 : Rat := ((46722964838308611603733956243843821274713226362369387331416791661184964075033481619775627819792240939571408182405443742030516 : Rat) / 46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055)
def q11EdgeS003G005082P03LogH1 : Rat := ((12184887746561896749100391362997173742220054148997639814757576401390548445293197403639123528674558327 : Rat) / 36234102269942346220384700485550755252921345646262224415210082932266897900768442811909297039159802565)
def q11EdgeS003G005082P03LogH2 : Rat := ((634121062336487628531653752012423019269997222330165867342190891525497649056 : Rat) / 3137529809153100723062435120310141439286975119492572431652541325289053658655)
def q11EdgeS003G005082P03LogH3 : Rat := ((164880208284194401640888975952983128627558318965095 : Rat) / 1141057437160780398337347924241524195183780444134237)
def q11EdgeS003G005082P03LogH4 : Rat := ((42850416628247459788908212 : Rat) / 381104068372454502739940859)
def q11EdgeS003G005082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P03LogP1 : Rat := ((56168904713242411854729 : Rat) / 3849536044166207098383241)
def q11EdgeS003G005082P03LogP2 : Rat := ((3154945856685305629108208362382867153799663441 : Rat) / 14818927755334810368017505509630184353036109664081)
def q11EdgeS003G005082P03LogP3 : Rat := ((177209853199595882185350133434465383744874230289764087147428784262489 : Rat) / 57045996530056376782953365823820753441581365808955862393682569550710066521)
def q11EdgeS003G005082P03LogP4 : Rat := ((9953683358615777045766473702256143265260936131761119080144733349662442423667168564871960481 : Rat) / 219600619817832401335664851427580334866189973613710451001273229892526653944051168557026042661574561)
def q11EdgeS003G005082P03LogP5 : Rat := ((559087492115876279306456933987791439392888119666835356252746761367369554418862780700795439640385144049605600964649 : Rat) / 845360501309985724715798761490353440949649038323322282654382087114464425386042393677524027145957226313144405510098474332201)
def q11EdgeS003G005082P03LogP6 : Rat := ((31403332071022322922780947984252162331729790604501875034440368444022231899334183636831837236878362351671926677355433294201524235652475121 : Rat) / 3254245720107204180429463718216654755260212795742446526747594468309867697888545180389152551981883880947285378693157047195461031577922265564245043441)
theorem q11EdgeS003G005082P03LogH6_exact : hsum (q11EdgeS003G005082P03LogY ^ 2) 6 0 = q11EdgeS003G005082P03LogH6 := by
  have hBridge1 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hInt2 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236999798973 : Int) * (-236999798973 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1962023456579 * 1962023456579 := rfl
  have hBridge6 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03LogY ^ 2) = (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) := pow_two q11EdgeS003G005082P03LogY
  have hBridge8 : (q11EdgeS003G005082P03LogY ^ 2) = N3.frac (56168904713242411854729) (3849536044166207098383241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G005082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G005082P03LogH5_exact : hsum (q11EdgeS003G005082P03LogY ^ 2) 5 1 = q11EdgeS003G005082P03LogH5 := by
  have hBridge1 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hInt2 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236999798973 : Int) * (-236999798973 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1962023456579 * 1962023456579 := rfl
  have hBridge6 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03LogY ^ 2) = (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) := pow_two q11EdgeS003G005082P03LogY
  have hBridge8 : (q11EdgeS003G005082P03LogY ^ 2) = N3.frac (56168904713242411854729) (3849536044166207098383241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56168904713242411854729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3849536044166207098383241 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH6)) = q11EdgeS003G005082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P03LogY ^ 2) 5 0 q11EdgeS003G005082P03LogH6 q11EdgeS003G005082P03LogH5 q11EdgeS003G005082P03LogH6_exact hBridge32
theorem q11EdgeS003G005082P03LogH4_exact : hsum (q11EdgeS003G005082P03LogY ^ 2) 4 2 = q11EdgeS003G005082P03LogH4 := by
  have hBridge1 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hInt2 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236999798973 : Int) * (-236999798973 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1962023456579 * 1962023456579 := rfl
  have hBridge6 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03LogY ^ 2) = (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) := pow_two q11EdgeS003G005082P03LogY
  have hBridge8 : (q11EdgeS003G005082P03LogY ^ 2) = N3.frac (56168904713242411854729) (3849536044166207098383241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P03LogH4 = N3.frac (42850416628247459788908212) (381104068372454502739940859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42344896485828278082215651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56168904713242411854729 : Int) * (1 : Int) * (42344896485828278082215651 : Int) = (56168904713242411854729 : Int) * 3849536044166207098383241 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH5) = N3.frac (56168904713242411854729) (42344896485828278082215651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42344896485828278082215651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (381104068372454502739940859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42344896485828278082215651 + (56168904713242411854729 : Int) * 9) * (381104068372454502739940859 : Int) = (42850416628247459788908212 : Int) * 9 * 42344896485828278082215651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH5)) = N3.frac (42850416628247459788908212) (381104068372454502739940859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (381104068372454502739940859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (381104068372454502739940859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42850416628247459788908212 : Int) * 381104068372454502739940859 = (42850416628247459788908212 : Int) * 381104068372454502739940859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH5)) = q11EdgeS003G005082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P03LogY ^ 2) 4 1 q11EdgeS003G005082P03LogH5 q11EdgeS003G005082P03LogH4 q11EdgeS003G005082P03LogH5_exact hBridge32
theorem q11EdgeS003G005082P03LogH3_exact : hsum (q11EdgeS003G005082P03LogY ^ 2) 3 3 = q11EdgeS003G005082P03LogH3 := by
  have hBridge1 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hInt2 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236999798973 : Int) * (-236999798973 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1962023456579 * 1962023456579 := rfl
  have hBridge6 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03LogY ^ 2) = (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) := pow_two q11EdgeS003G005082P03LogY
  have hBridge8 : (q11EdgeS003G005082P03LogY ^ 2) = N3.frac (56168904713242411854729) (3849536044166207098383241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P03LogH3 = N3.frac (164880208284194401640888975952983128627558318965095) (1141057437160780398337347924241524195183780444134237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P03LogH4 = N3.frac (42850416628247459788908212) (381104068372454502739940859) := rfl
  have hInt19 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (381104068372454502739940859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (163008205308682914048192560605932027883397206304891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56168904713242411854729 : Int) * (42850416628247459788908212 : Int) * (163008205308682914048192560605932027883397206304891 : Int) = (267428996501641084670916478150157249165873237172 : Int) * 3849536044166207098383241 * 381104068372454502739940859 := rfl
  have hBridge23 : ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH4) = N3.frac (267428996501641084670916478150157249165873237172) (163008205308682914048192560605932027883397206304891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (163008205308682914048192560605932027883397206304891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1141057437160780398337347924241524195183780444134237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 163008205308682914048192560605932027883397206304891 + (267428996501641084670916478150157249165873237172 : Int) * 7) * (1141057437160780398337347924241524195183780444134237 : Int) = (164880208284194401640888975952983128627558318965095 : Int) * 7 * 163008205308682914048192560605932027883397206304891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH4)) = N3.frac (164880208284194401640888975952983128627558318965095) (1141057437160780398337347924241524195183780444134237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1141057437160780398337347924241524195183780444134237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1141057437160780398337347924241524195183780444134237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (164880208284194401640888975952983128627558318965095 : Int) * 1141057437160780398337347924241524195183780444134237 = (164880208284194401640888975952983128627558318965095 : Int) * 1141057437160780398337347924241524195183780444134237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH4)) = q11EdgeS003G005082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P03LogY ^ 2) 3 2 q11EdgeS003G005082P03LogH4 q11EdgeS003G005082P03LogH3 q11EdgeS003G005082P03LogH4_exact hBridge32
theorem q11EdgeS003G005082P03LogH2_exact : hsum (q11EdgeS003G005082P03LogY ^ 2) 2 4 = q11EdgeS003G005082P03LogH2 := by
  have hBridge1 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hInt2 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236999798973 : Int) * (-236999798973 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1962023456579 * 1962023456579 := rfl
  have hBridge6 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03LogY ^ 2) = (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) := pow_two q11EdgeS003G005082P03LogY
  have hBridge8 : (q11EdgeS003G005082P03LogY ^ 2) = N3.frac (56168904713242411854729) (3849536044166207098383241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P03LogH2 = N3.frac (634121062336487628531653752012423019269997222330165867342190891525497649056) (3137529809153100723062435120310141439286975119492572431652541325289053658655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P03LogH3 = N3.frac (164880208284194401640888975952983128627558318965095) (1141057437160780398337347924241524195183780444134237) := rfl
  have hInt19 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1141057437160780398337347924241524195183780444134237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (627505961830620144612487024062028287857395023898514486330508265057810731731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56168904713242411854729 : Int) * (164880208284194401640888975952983128627558318965095 : Int) * (627505961830620144612487024062028287857395023898514486330508265057810731731 : Int) = (1323020101173496783833345590078946282520439686330276202336525293537383465 : Int) * 3849536044166207098383241 * 1141057437160780398337347924241524195183780444134237 := rfl
  have hBridge23 : ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH3) = N3.frac (1323020101173496783833345590078946282520439686330276202336525293537383465) (627505961830620144612487024062028287857395023898514486330508265057810731731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (627505961830620144612487024062028287857395023898514486330508265057810731731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3137529809153100723062435120310141439286975119492572431652541325289053658655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 627505961830620144612487024062028287857395023898514486330508265057810731731 + (1323020101173496783833345590078946282520439686330276202336525293537383465 : Int) * 5) * (3137529809153100723062435120310141439286975119492572431652541325289053658655 : Int) = (634121062336487628531653752012423019269997222330165867342190891525497649056 : Int) * 5 * 627505961830620144612487024062028287857395023898514486330508265057810731731 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH3)) = N3.frac (634121062336487628531653752012423019269997222330165867342190891525497649056) (3137529809153100723062435120310141439286975119492572431652541325289053658655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3137529809153100723062435120310141439286975119492572431652541325289053658655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3137529809153100723062435120310141439286975119492572431652541325289053658655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (634121062336487628531653752012423019269997222330165867342190891525497649056 : Int) * 3137529809153100723062435120310141439286975119492572431652541325289053658655 = (634121062336487628531653752012423019269997222330165867342190891525497649056 : Int) * 3137529809153100723062435120310141439286975119492572431652541325289053658655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH3)) = q11EdgeS003G005082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P03LogY ^ 2) 2 3 q11EdgeS003G005082P03LogH3 q11EdgeS003G005082P03LogH2 q11EdgeS003G005082P03LogH3_exact hBridge32
theorem q11EdgeS003G005082P03LogH1_exact : hsum (q11EdgeS003G005082P03LogY ^ 2) 1 5 = q11EdgeS003G005082P03LogH1 := by
  have hBridge1 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hInt2 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236999798973 : Int) * (-236999798973 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1962023456579 * 1962023456579 := rfl
  have hBridge6 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03LogY ^ 2) = (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) := pow_two q11EdgeS003G005082P03LogY
  have hBridge8 : (q11EdgeS003G005082P03LogY ^ 2) = N3.frac (56168904713242411854729) (3849536044166207098383241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P03LogH1 = N3.frac (12184887746561896749100391362997173742220054148997639814757576401390548445293197403639123528674558327) (36234102269942346220384700485550755252921345646262224415210082932266897900768442811909297039159802565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P03LogH2 = N3.frac (634121062336487628531653752012423019269997222330165867342190891525497649056) (3137529809153100723062435120310141439286975119492572431652541325289053658655) := rfl
  have hInt19 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3137529809153100723062435120310141439286975119492572431652541325289053658655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12078034089980782073461566828516918417640448548754074805070027644088965966922814270636432346386600855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56168904713242411854729 : Int) * (634121062336487628531653752012423019269997222330165867342190891525497649056 : Int) * (12078034089980782073461566828516918417640448548754074805070027644088965966922814270636432346386600855 : Int) = (35617885527038225212941511493418441526535200081188336562516252433860826123461044334230394095985824 : Int) * 3849536044166207098383241 * 3137529809153100723062435120310141439286975119492572431652541325289053658655 := rfl
  have hBridge23 : ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH2) = N3.frac (35617885527038225212941511493418441526535200081188336562516252433860826123461044334230394095985824) (12078034089980782073461566828516918417640448548754074805070027644088965966922814270636432346386600855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12078034089980782073461566828516918417640448548754074805070027644088965966922814270636432346386600855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36234102269942346220384700485550755252921345646262224415210082932266897900768442811909297039159802565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12078034089980782073461566828516918417640448548754074805070027644088965966922814270636432346386600855 + (35617885527038225212941511493418441526535200081188336562516252433860826123461044334230394095985824 : Int) * 3) * (36234102269942346220384700485550755252921345646262224415210082932266897900768442811909297039159802565 : Int) = (12184887746561896749100391362997173742220054148997639814757576401390548445293197403639123528674558327 : Int) * 3 * 12078034089980782073461566828516918417640448548754074805070027644088965966922814270636432346386600855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH2)) = N3.frac (12184887746561896749100391362997173742220054148997639814757576401390548445293197403639123528674558327) (36234102269942346220384700485550755252921345646262224415210082932266897900768442811909297039159802565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36234102269942346220384700485550755252921345646262224415210082932266897900768442811909297039159802565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36234102269942346220384700485550755252921345646262224415210082932266897900768442811909297039159802565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12184887746561896749100391362997173742220054148997639814757576401390548445293197403639123528674558327 : Int) * 36234102269942346220384700485550755252921345646262224415210082932266897900768442811909297039159802565 = (12184887746561896749100391362997173742220054148997639814757576401390548445293197403639123528674558327 : Int) * 36234102269942346220384700485550755252921345646262224415210082932266897900768442811909297039159802565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH2)) = q11EdgeS003G005082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P03LogY ^ 2) 1 4 q11EdgeS003G005082P03LogH2 q11EdgeS003G005082P03LogH1 q11EdgeS003G005082P03LogH2_exact hBridge32
theorem q11EdgeS003G005082P03LogH0_exact : hsum (q11EdgeS003G005082P03LogY ^ 2) 0 6 = q11EdgeS003G005082P03LogH0 := by
  have hBridge1 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hInt2 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-236999798973 : Int) * (-236999798973 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1962023456579 * 1962023456579 := rfl
  have hBridge6 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03LogY ^ 2) = (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) := pow_two q11EdgeS003G005082P03LogY
  have hBridge8 : (q11EdgeS003G005082P03LogY ^ 2) = N3.frac (56168904713242411854729) (3849536044166207098383241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G005082P03LogH0 = N3.frac (46722964838308611603733956243843821274713226362369387331416791661184964075033481619775627819792240939571408182405443742030516) (46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G005082P03LogH1 = N3.frac (12184887746561896749100391362997173742220054148997639814757576401390548445293197403639123528674558327) (36234102269942346220384700485550755252921345646262224415210082932266897900768442811909297039159802565) := rfl
  have hInt19 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36234102269942346220384700485550755252921345646262224415210082932266897900768442811909297039159802565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (56168904713242411854729 : Int) * (12184887746561896749100391362997173742220054148997639814757576401390548445293197403639123528674558327 : Int) * (46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055 : Int) = (228137266259396744365024361874382022482529254586661785425776869889420678801149967511806326764593492348465879350027653759461 : Int) * 3849536044166207098383241 * 36234102269942346220384700485550755252921345646262224415210082932266897900768442811909297039159802565 := rfl
  have hBridge23 : ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH1) = N3.frac (228137266259396744365024361874382022482529254586661785425776869889420678801149967511806326764593492348465879350027653759461) (46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055 + (228137266259396744365024361874382022482529254586661785425776869889420678801149967511806326764593492348465879350027653759461 : Int) * 1) * (46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055 : Int) = (46722964838308611603733956243843821274713226362369387331416791661184964075033481619775627819792240939571408182405443742030516 : Int) * 1 * 46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH1)) = N3.frac (46722964838308611603733956243843821274713226362369387331416791661184964075033481619775627819792240939571408182405443742030516) (46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (46722964838308611603733956243843821274713226362369387331416791661184964075033481619775627819792240939571408182405443742030516 : Int) * 46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055 = (46722964838308611603733956243843821274713226362369387331416791661184964075033481619775627819792240939571408182405443742030516 : Int) * 46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G005082P03LogY ^ 2) * q11EdgeS003G005082P03LogH1)) = q11EdgeS003G005082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G005082P03LogY ^ 2) 0 5 q11EdgeS003G005082P03LogH1 q11EdgeS003G005082P03LogH0 q11EdgeS003G005082P03LogH1_exact hBridge32
theorem q11EdgeS003G005082P03LogP0_exact : (q11EdgeS003G005082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P03LogP0 := by
  have hBridge1 : q11EdgeS003G005082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G005082P03LogP1_exact : (q11EdgeS003G005082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P03LogP1 := by
  have hBridge1 : q11EdgeS003G005082P03LogP1 = N3.frac (56168904713242411854729) (3849536044166207098383241) := rfl
  have hBridge2 : q11EdgeS003G005082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hInt4 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236999798973 : Int) * (-236999798973 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1962023456579 * 1962023456579 := rfl
  have hBridge8 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P03LogY ^ 2) = (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) := pow_two q11EdgeS003G005082P03LogY
  have hBridge10 : (q11EdgeS003G005082P03LogY ^ 2) = N3.frac (56168904713242411854729) (3849536044166207098383241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (56168904713242411854729 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1 * 3849536044166207098383241 := rfl
  have hBridge15 : (q11EdgeS003G005082P03LogP0 * (q11EdgeS003G005082P03LogY ^ 2)) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56168904713242411854729 : Int) * 3849536044166207098383241 = (56168904713242411854729 : Int) * 3849536044166207098383241 := rfl
  have hBridge19 : (q11EdgeS003G005082P03LogP0 * (q11EdgeS003G005082P03LogY ^ 2)) = q11EdgeS003G005082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P03LogY ^ 2) 0 q11EdgeS003G005082P03LogP0 q11EdgeS003G005082P03LogP1 q11EdgeS003G005082P03LogP0_exact hBridge19
theorem q11EdgeS003G005082P03LogP2_exact : (q11EdgeS003G005082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P03LogP2 := by
  have hBridge1 : q11EdgeS003G005082P03LogP2 = N3.frac (3154945856685305629108208362382867153799663441) (14818927755334810368017505509630184353036109664081) := rfl
  have hBridge2 : q11EdgeS003G005082P03LogP1 = N3.frac (56168904713242411854729) (3849536044166207098383241) := rfl
  have hBridge3 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hInt4 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236999798973 : Int) * (-236999798973 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1962023456579 * 1962023456579 := rfl
  have hBridge8 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P03LogY ^ 2) = (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) := pow_two q11EdgeS003G005082P03LogY
  have hBridge10 : (q11EdgeS003G005082P03LogY ^ 2) = N3.frac (56168904713242411854729) (3849536044166207098383241) := hBridge9.trans hBridge8
  have hInt11 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14818927755334810368017505509630184353036109664081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56168904713242411854729 : Int) * (56168904713242411854729 : Int) * (14818927755334810368017505509630184353036109664081 : Int) = (3154945856685305629108208362382867153799663441 : Int) * 3849536044166207098383241 * 3849536044166207098383241 := rfl
  have hBridge15 : (q11EdgeS003G005082P03LogP1 * (q11EdgeS003G005082P03LogY ^ 2)) = N3.frac (3154945856685305629108208362382867153799663441) (14818927755334810368017505509630184353036109664081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14818927755334810368017505509630184353036109664081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14818927755334810368017505509630184353036109664081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3154945856685305629108208362382867153799663441 : Int) * 14818927755334810368017505509630184353036109664081 = (3154945856685305629108208362382867153799663441 : Int) * 14818927755334810368017505509630184353036109664081 := rfl
  have hBridge19 : (q11EdgeS003G005082P03LogP1 * (q11EdgeS003G005082P03LogY ^ 2)) = q11EdgeS003G005082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P03LogY ^ 2) 1 q11EdgeS003G005082P03LogP1 q11EdgeS003G005082P03LogP2 q11EdgeS003G005082P03LogP1_exact hBridge19
theorem q11EdgeS003G005082P03LogP3_exact : (q11EdgeS003G005082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P03LogP3 := by
  have hBridge1 : q11EdgeS003G005082P03LogP3 = N3.frac (177209853199595882185350133434465383744874230289764087147428784262489) (57045996530056376782953365823820753441581365808955862393682569550710066521) := rfl
  have hBridge2 : q11EdgeS003G005082P03LogP2 = N3.frac (3154945856685305629108208362382867153799663441) (14818927755334810368017505509630184353036109664081) := rfl
  have hBridge3 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hInt4 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236999798973 : Int) * (-236999798973 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1962023456579 * 1962023456579 := rfl
  have hBridge8 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P03LogY ^ 2) = (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) := pow_two q11EdgeS003G005082P03LogY
  have hBridge10 : (q11EdgeS003G005082P03LogY ^ 2) = N3.frac (56168904713242411854729) (3849536044166207098383241) := hBridge9.trans hBridge8
  have hInt11 : (14818927755334810368017505509630184353036109664081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (57045996530056376782953365823820753441581365808955862393682569550710066521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3154945856685305629108208362382867153799663441 : Int) * (56168904713242411854729 : Int) * (57045996530056376782953365823820753441581365808955862393682569550710066521 : Int) = (177209853199595882185350133434465383744874230289764087147428784262489 : Int) * 14818927755334810368017505509630184353036109664081 * 3849536044166207098383241 := rfl
  have hBridge15 : (q11EdgeS003G005082P03LogP2 * (q11EdgeS003G005082P03LogY ^ 2)) = N3.frac (177209853199595882185350133434465383744874230289764087147428784262489) (57045996530056376782953365823820753441581365808955862393682569550710066521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (57045996530056376782953365823820753441581365808955862393682569550710066521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (57045996530056376782953365823820753441581365808955862393682569550710066521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (177209853199595882185350133434465383744874230289764087147428784262489 : Int) * 57045996530056376782953365823820753441581365808955862393682569550710066521 = (177209853199595882185350133434465383744874230289764087147428784262489 : Int) * 57045996530056376782953365823820753441581365808955862393682569550710066521 := rfl
  have hBridge19 : (q11EdgeS003G005082P03LogP2 * (q11EdgeS003G005082P03LogY ^ 2)) = q11EdgeS003G005082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P03LogY ^ 2) 2 q11EdgeS003G005082P03LogP2 q11EdgeS003G005082P03LogP3 q11EdgeS003G005082P03LogP2_exact hBridge19
theorem q11EdgeS003G005082P03LogP4_exact : (q11EdgeS003G005082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P03LogP4 := by
  have hBridge1 : q11EdgeS003G005082P03LogP4 = N3.frac (9953683358615777045766473702256143265260936131761119080144733349662442423667168564871960481) (219600619817832401335664851427580334866189973613710451001273229892526653944051168557026042661574561) := rfl
  have hBridge2 : q11EdgeS003G005082P03LogP3 = N3.frac (177209853199595882185350133434465383744874230289764087147428784262489) (57045996530056376782953365823820753441581365808955862393682569550710066521) := rfl
  have hBridge3 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hInt4 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236999798973 : Int) * (-236999798973 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1962023456579 * 1962023456579 := rfl
  have hBridge8 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P03LogY ^ 2) = (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) := pow_two q11EdgeS003G005082P03LogY
  have hBridge10 : (q11EdgeS003G005082P03LogY ^ 2) = N3.frac (56168904713242411854729) (3849536044166207098383241) := hBridge9.trans hBridge8
  have hInt11 : (57045996530056376782953365823820753441581365808955862393682569550710066521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (219600619817832401335664851427580334866189973613710451001273229892526653944051168557026042661574561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (177209853199595882185350133434465383744874230289764087147428784262489 : Int) * (56168904713242411854729 : Int) * (219600619817832401335664851427580334866189973613710451001273229892526653944051168557026042661574561 : Int) = (9953683358615777045766473702256143265260936131761119080144733349662442423667168564871960481 : Int) * 57045996530056376782953365823820753441581365808955862393682569550710066521 * 3849536044166207098383241 := rfl
  have hBridge15 : (q11EdgeS003G005082P03LogP3 * (q11EdgeS003G005082P03LogY ^ 2)) = N3.frac (9953683358615777045766473702256143265260936131761119080144733349662442423667168564871960481) (219600619817832401335664851427580334866189973613710451001273229892526653944051168557026042661574561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219600619817832401335664851427580334866189973613710451001273229892526653944051168557026042661574561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (219600619817832401335664851427580334866189973613710451001273229892526653944051168557026042661574561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9953683358615777045766473702256143265260936131761119080144733349662442423667168564871960481 : Int) * 219600619817832401335664851427580334866189973613710451001273229892526653944051168557026042661574561 = (9953683358615777045766473702256143265260936131761119080144733349662442423667168564871960481 : Int) * 219600619817832401335664851427580334866189973613710451001273229892526653944051168557026042661574561 := rfl
  have hBridge19 : (q11EdgeS003G005082P03LogP3 * (q11EdgeS003G005082P03LogY ^ 2)) = q11EdgeS003G005082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P03LogY ^ 2) 3 q11EdgeS003G005082P03LogP3 q11EdgeS003G005082P03LogP4 q11EdgeS003G005082P03LogP3_exact hBridge19
theorem q11EdgeS003G005082P03LogP5_exact : (q11EdgeS003G005082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P03LogP5 := by
  have hBridge1 : q11EdgeS003G005082P03LogP5 = N3.frac (559087492115876279306456933987791439392888119666835356252746761367369554418862780700795439640385144049605600964649) (845360501309985724715798761490353440949649038323322282654382087114464425386042393677524027145957226313144405510098474332201) := rfl
  have hBridge2 : q11EdgeS003G005082P03LogP4 = N3.frac (9953683358615777045766473702256143265260936131761119080144733349662442423667168564871960481) (219600619817832401335664851427580334866189973613710451001273229892526653944051168557026042661574561) := rfl
  have hBridge3 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hInt4 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236999798973 : Int) * (-236999798973 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1962023456579 * 1962023456579 := rfl
  have hBridge8 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P03LogY ^ 2) = (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) := pow_two q11EdgeS003G005082P03LogY
  have hBridge10 : (q11EdgeS003G005082P03LogY ^ 2) = N3.frac (56168904713242411854729) (3849536044166207098383241) := hBridge9.trans hBridge8
  have hInt11 : (219600619817832401335664851427580334866189973613710451001273229892526653944051168557026042661574561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (845360501309985724715798761490353440949649038323322282654382087114464425386042393677524027145957226313144405510098474332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9953683358615777045766473702256143265260936131761119080144733349662442423667168564871960481 : Int) * (56168904713242411854729 : Int) * (845360501309985724715798761490353440949649038323322282654382087114464425386042393677524027145957226313144405510098474332201 : Int) = (559087492115876279306456933987791439392888119666835356252746761367369554418862780700795439640385144049605600964649 : Int) * 219600619817832401335664851427580334866189973613710451001273229892526653944051168557026042661574561 * 3849536044166207098383241 := rfl
  have hBridge15 : (q11EdgeS003G005082P03LogP4 * (q11EdgeS003G005082P03LogY ^ 2)) = N3.frac (559087492115876279306456933987791439392888119666835356252746761367369554418862780700795439640385144049605600964649) (845360501309985724715798761490353440949649038323322282654382087114464425386042393677524027145957226313144405510098474332201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (845360501309985724715798761490353440949649038323322282654382087114464425386042393677524027145957226313144405510098474332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (845360501309985724715798761490353440949649038323322282654382087114464425386042393677524027145957226313144405510098474332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (559087492115876279306456933987791439392888119666835356252746761367369554418862780700795439640385144049605600964649 : Int) * 845360501309985724715798761490353440949649038323322282654382087114464425386042393677524027145957226313144405510098474332201 = (559087492115876279306456933987791439392888119666835356252746761367369554418862780700795439640385144049605600964649 : Int) * 845360501309985724715798761490353440949649038323322282654382087114464425386042393677524027145957226313144405510098474332201 := rfl
  have hBridge19 : (q11EdgeS003G005082P03LogP4 * (q11EdgeS003G005082P03LogY ^ 2)) = q11EdgeS003G005082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P03LogY ^ 2) 4 q11EdgeS003G005082P03LogP4 q11EdgeS003G005082P03LogP5 q11EdgeS003G005082P03LogP4_exact hBridge19
theorem q11EdgeS003G005082P03LogP6_exact : (q11EdgeS003G005082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P03LogP6 := by
  have hBridge1 : q11EdgeS003G005082P03LogP6 = N3.frac (31403332071022322922780947984252162331729790604501875034440368444022231899334183636831837236878362351671926677355433294201524235652475121) (3254245720107204180429463718216654755260212795742446526747594468309867697888545180389152551981883880947285378693157047195461031577922265564245043441) := rfl
  have hBridge2 : q11EdgeS003G005082P03LogP5 = N3.frac (559087492115876279306456933987791439392888119666835356252746761367369554418862780700795439640385144049605600964649) (845360501309985724715798761490353440949649038323322282654382087114464425386042393677524027145957226313144405510098474332201) := rfl
  have hBridge3 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hInt4 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-236999798973 : Int) * (-236999798973 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1962023456579 * 1962023456579 := rfl
  have hBridge8 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P03LogY ^ 2) = (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) := pow_two q11EdgeS003G005082P03LogY
  have hBridge10 : (q11EdgeS003G005082P03LogY ^ 2) = N3.frac (56168904713242411854729) (3849536044166207098383241) := hBridge9.trans hBridge8
  have hInt11 : (845360501309985724715798761490353440949649038323322282654382087114464425386042393677524027145957226313144405510098474332201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3254245720107204180429463718216654755260212795742446526747594468309867697888545180389152551981883880947285378693157047195461031577922265564245043441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (559087492115876279306456933987791439392888119666835356252746761367369554418862780700795439640385144049605600964649 : Int) * (56168904713242411854729 : Int) * (3254245720107204180429463718216654755260212795742446526747594468309867697888545180389152551981883880947285378693157047195461031577922265564245043441 : Int) = (31403332071022322922780947984252162331729790604501875034440368444022231899334183636831837236878362351671926677355433294201524235652475121 : Int) * 845360501309985724715798761490353440949649038323322282654382087114464425386042393677524027145957226313144405510098474332201 * 3849536044166207098383241 := rfl
  have hBridge15 : (q11EdgeS003G005082P03LogP5 * (q11EdgeS003G005082P03LogY ^ 2)) = N3.frac (31403332071022322922780947984252162331729790604501875034440368444022231899334183636831837236878362351671926677355433294201524235652475121) (3254245720107204180429463718216654755260212795742446526747594468309867697888545180389152551981883880947285378693157047195461031577922265564245043441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3254245720107204180429463718216654755260212795742446526747594468309867697888545180389152551981883880947285378693157047195461031577922265564245043441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3254245720107204180429463718216654755260212795742446526747594468309867697888545180389152551981883880947285378693157047195461031577922265564245043441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31403332071022322922780947984252162331729790604501875034440368444022231899334183636831837236878362351671926677355433294201524235652475121 : Int) * 3254245720107204180429463718216654755260212795742446526747594468309867697888545180389152551981883880947285378693157047195461031577922265564245043441 = (31403332071022322922780947984252162331729790604501875034440368444022231899334183636831837236878362351671926677355433294201524235652475121 : Int) * 3254245720107204180429463718216654755260212795742446526747594468309867697888545180389152551981883880947285378693157047195461031577922265564245043441 := rfl
  have hBridge19 : (q11EdgeS003G005082P03LogP5 * (q11EdgeS003G005082P03LogY ^ 2)) = q11EdgeS003G005082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P03LogY ^ 2) 5 q11EdgeS003G005082P03LogP5 q11EdgeS003G005082P03LogP6 q11EdgeS003G005082P03LogP5_exact hBridge19
def q11EdgeS003G005082P03LogPositive : QI := ⟨((1257315558631 : Rat) / 1099511627776), ((628657779319 : Rat) / 549755813888)⟩
theorem q11EdgeS003G005082P03LogPositive_exact : logPos q11EdgeS003G005082P03LogArgument q11EdgeS003G005082P03LogK = q11EdgeS003G005082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G005082P03LogArgument q11EdgeS003G005082P03LogK q11EdgeS003G005082P03LogDown q11EdgeS003G005082P03LogUp q11EdgeS003G005082P03LogY q11EdgeS003G005082P03LogH0 q11EdgeS003G005082P03LogP6 q11EdgeS003G005082P03LogPositive
    q11EdgeS003G005082P03LogDown_exact q11EdgeS003G005082P03LogUp_exact q11EdgeS003G005082P03LogY_exact q11EdgeS003G005082P03LogH0_exact q11EdgeS003G005082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P03LogDown = N3.frac (862511828803) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G005082P03LogUp = N3.frac (215627957201) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G005082P03LogY = N3.frac (-236999798973) (1962023456579) := rfl
  have hBridge7 : q11EdgeS003G005082P03LogH0 = N3.frac (46722964838308611603733956243843821274713226362369387331416791661184964075033481619775627819792240939571408182405443742030516) (46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055) := rfl
  have hBridge8 : q11EdgeS003G005082P03LogP6 = N3.frac (31403332071022322922780947984252162331729790604501875034440368444022231899334183636831837236878362351671926677355433294201524235652475121) (3254245720107204180429463718216654755260212795742446526747594468309867697888545180389152551981883880947285378693157047195461031577922265564245043441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (862511828803 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 862511828802 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G005082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1962023456579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1962023456578 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-236999798973 : Int) * 1 < (0 : Int) * 1962023456579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236999798972 rfl
  have hBridge16 : q11EdgeS003G005082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G005082P03LogY) = N3.frac (236999798973) (1962023456579) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-236999798973) (1962023456579))
  have hInt18 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91223942305956594704682081113664874847704033375742641298250975876893598335833856353731373296177937392412942731871470426496662310975020845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-236999798973 : Int) * (46722964838308611603733956243843821274713226362369387331416791661184964075033481619775627819792240939571408182405443742030516 : Int) * (91223942305956594704682081113664874847704033375742641298250975876893598335833856353731373296177937392412942731871470426496662310975020845 : Int) = (-11073333274101688399419682765964963810915175256105788849514952550977459212753162032131114214655627373303604380008617482442093162831460068 : Int) * 1962023456579 * 46494827572049214859368931881969439252230697107782725545991014791295543396232331652263821493027647447222942303055416088271055 := rfl
  have hBridge22 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogH0) = N3.frac (-11073333274101688399419682765964963810915175256105788849514952550977459212753162032131114214655627373303604380008617482442093162831460068) (91223942305956594704682081113664874847704033375742641298250975876893598335833856353731373296177937392412942731871470426496662310975020845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (91223942305956594704682081113664874847704033375742641298250975876893598335833856353731373296177937392412942731871470426496662310975020845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91223942305956594704682081113664874847704033375742641298250975876893598335833856353731373296177937392412942731871470426496662310975020845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11073333274101688399419682765964963810915175256105788849514952550977459212753162032131114214655627373303604380008617482442093162831460068 : Int) * (91223942305956594704682081113664874847704033375742641298250975876893598335833856353731373296177937392412942731871470426496662310975020845 : Int) = (-22146666548203376798839365531929927621830350512211577699029905101954918425506324064262228429311254746607208760017234964884186325662920136 : Int) * 1 * 91223942305956594704682081113664874847704033375742641298250975876893598335833856353731373296177937392412942731871470426496662310975020845 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogH0)) = N3.frac (-22146666548203376798839365531929927621830350512211577699029905101954918425506324064262228429311254746607208760017234964884186325662920136) (91223942305956594704682081113664874847704033375742641298250975876893598335833856353731373296177937392412942731871470426496662310975020845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3254245720107204180429463718216654755260212795742446526747594468309867697888545180389152551981883880947285378693157047195461031577922265564245043441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6384906436322153708525935189110710612521919992093680229039388277386666296665460714716736174396034789084396179590294987552531491016012114065326841924678832248339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (236999798973 : Int) * (31403332071022322922780947984252162331729790604501875034440368444022231899334183636831837236878362351671926677355433294201524235652475121 : Int) * (6384906436322153708525935189110710612521919992093680229039388277386666296665460714716736174396034789084396179590294987552531491016012114065326841924678832248339 : Int) = (7442583387914654291294574474382132042360523312622328531963934772789321763684989494476211463746427659399698152980833521995072410399824083166883850733 : Int) * 1962023456579 * 3254245720107204180429463718216654755260212795742446526747594468309867697888545180389152551981883880947285378693157047195461031577922265564245043441 := rfl
  have hBridge32 : ((-q11EdgeS003G005082P03LogY) * q11EdgeS003G005082P03LogP6) = N3.frac (7442583387914654291294574474382132042360523312622328531963934772789321763684989494476211463746427659399698152980833521995072410399824083166883850733) (6384906436322153708525935189110710612521919992093680229039388277386666296665460714716736174396034789084396179590294987552531491016012114065326841924678832248339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1962023456579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-236999798973 : Int) * (-236999798973 : Int) * (3849536044166207098383241 : Int) = (56168904713242411854729 : Int) * 1962023456579 * 1962023456579 := rfl
  have hBridge37 : (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) = N3.frac (56168904713242411854729) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G005082P03LogY ^ 2) = (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogY) := pow_two q11EdgeS003G005082P03LogY
  have hBridge39 : (q11EdgeS003G005082P03LogY ^ 2) = N3.frac (56168904713242411854729) (3849536044166207098383241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3849536044166207098383241 - (56168904713242411854729 : Int) * 1) * (3849536044166207098383241 : Int) = (3793367139452964686528512 : Int) * 1 * 3849536044166207098383241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G005082P03LogY ^ 2)) = N3.frac (3793367139452964686528512) (3849536044166207098383241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6384906436322153708525935189110710612521919992093680229039388277386666296665460714716736174396034789084396179590294987552531491016012114065326841924678832248339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3849536044166207098383241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6291743728632160995338092890631821336143032476426657833751565267018968469121984364438924476912159300433707360944758278572724467033375353182735474858125634306048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3793367139452964686528512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (7442583387914654291294574474382132042360523312622328531963934772789321763684989494476211463746427659399698152980833521995072410399824083166883850733 : Int) * 3849536044166207098383241 * (6291743728632160995338092890631821336143032476426657833751565267018968469121984364438924476912159300433707360944758278572724467033375353182735474858125634306048 : Int) = (7442583387914654291294574474382132042360523312622328531963934772789321763684989494476211463746427659399698152980833521995072410399824083166883850733 : Int) * 6384906436322153708525935189110710612521919992093680229039388277386666296665460714716736174396034789084396179590294987552531491016012114065326841924678832248339 * (3793367139452964686528512 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G005082P03LogY) * q11EdgeS003G005082P03LogP6) / ((1 : Rat) - (q11EdgeS003G005082P03LogY ^ 2))) = N3.frac (7442583387914654291294574474382132042360523312622328531963934772789321763684989494476211463746427659399698152980833521995072410399824083166883850733) (6291743728632160995338092890631821336143032476426657833751565267018968469121984364438924476912159300433707360944758278572724467033375353182735474858125634306048) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6291743728632160995338092890631821336143032476426657833751565267018968469121984364438924476912159300433707360944758278572724467033375353182735474858125634306048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3145871864316080497669046445315910668071516238213328916875782633509484234560992182219462238456079650216853680472379139286362233516687676591367737429062817153024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (7442583387914654291294574474382132042360523312622328531963934772789321763684989494476211463746427659399698152980833521995072410399824083166883850733 : Int) * (3145871864316080497669046445315910668071516238213328916875782633509484234560992182219462238456079650216853680472379139286362233516687676591367737429062817153024 : Int) = (7442583387914654291294574474382132042360523312622328531963934772789321763684989494476211463746427659399698152980833521995072410399824083166883850733 : Int) * 1 * 6291743728632160995338092890631821336143032476426657833751565267018968469121984364438924476912159300433707360944758278572724467033375353182735474858125634306048 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G005082P03LogY) * q11EdgeS003G005082P03LogP6) / ((1 : Rat) - (q11EdgeS003G005082P03LogY ^ 2)))) = N3.frac (7442583387914654291294574474382132042360523312622328531963934772789321763684989494476211463746427659399698152980833521995072410399824083166883850733) (3145871864316080497669046445315910668071516238213328916875782633509484234560992182219462238456079650216853680472379139286362233516687676591367737429062817153024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G005082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G005082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G005082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G005082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((215627957201 : Int) * 1099511627776 - (862511828803 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G005082P03LogUp - q11EdgeS003G005082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (862511828803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (862511828803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (862511828803 : Int) = (1 : Int) * 1099511627776 * (862511828803 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G005082P03LogUp - q11EdgeS003G005082P03LogDown) / q11EdgeS003G005082P03LogDown) = N3.frac (1) (862511828803) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (91223942305956594704682081113664874847704033375742641298250975876893598335833856353731373296177937392412942731871470426496662310975020845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3145871864316080497669046445315910668071516238213328916875782633509484234560992182219462238456079650216853680472379139286362233516687676591367737429062817153024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-22146666548203376798839365531929927621830350512211577699029905101954918425506324064262228429311254746607208760017234964884186325662920136 : Int) * 3145871864316080497669046445315910668071516238213328916875782633509484234560992182219462238456079650216853680472379139286362233516687676591367737429062817153024 - (7442583387914654291294574474382132042360523312622328531963934772789321763684989494476211463746427659399698152980833521995072410399824083166883850733 : Int) * 91223942305956594704682081113664874847704033375742641298250975876893598335833856353731373296177937392412942731871470426496662310975020845) * (173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320 : Int) = (-42005218566597795540440649993512333667399879292885667997768194499237956930867317676036047382368631942822134533745688368108954171286773485479030498871717883249131 : Int) * 91223942305956594704682081113664874847704033375742641298250975876893598335833856353731373296177937392412942731871470426496662310975020845 * 3145871864316080497669046445315910668071516238213328916875782633509484234560992182219462238456079650216853680472379139286362233516687676591367737429062817153024 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P03LogY) * q11EdgeS003G005082P03LogP6) / ((1 : Rat) - (q11EdgeS003G005082P03LogY ^ 2))))) = N3.frac (-42005218566597795540440649993512333667399879292885667997768194499237956930867317676036047382368631942822134533745688368108954171286773485479030498871717883249131) (173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G005082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (16500754598368113267116313409078129457848872480557736437622837528516925134740311624724428473957479549591727488134465471339218410817892285587809139118047232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-42005218566597795540440649993512333667399879292885667997768194499237956930867317676036047382368631942822134533745688368108954171286773485479030498871717883249131 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320) * (16500754598368113267116313409078129457848872480557736437622837528516925134740311624724428473957479549591727488134465471339218410817892285587809139118047232000000000000000000000 : Int) = (18868973243741293589257162070295048102346374550611287992873040061604157627274815633923764676507940980130173446462816650592330160394737541852984318919242441766480406213185220613 : Int) * 173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P03LogY) * q11EdgeS003G005082P03LogP6) / ((1 : Rat) - (q11EdgeS003G005082P03LogY ^ 2))))) + ((q11EdgeS003G005082P03LogK : Rat) * L2.lo)) = N3.frac (18868973243741293589257162070295048102346374550611287992873040061604157627274815633923764676507940980130173446462816650592330160394737541852984318919242441766480406213185220613) (16500754598368113267116313409078129457848872480557736437622837528516925134740311624724428473957479549591727488134465471339218410817892285587809139118047232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (91223942305956594704682081113664874847704033375742641298250975876893598335833856353731373296177937392412942731871470426496662310975020845 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3145871864316080497669046445315910668071516238213328916875782633509484234560992182219462238456079650216853680472379139286362233516687676591367737429062817153024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-22146666548203376798839365531929927621830350512211577699029905101954918425506324064262228429311254746607208760017234964884186325662920136 : Int) * 3145871864316080497669046445315910668071516238213328916875782633509484234560992182219462238456079650216853680472379139286362233516687676591367737429062817153024 + (7442583387914654291294574474382132042360523312622328531963934772789321763684989494476211463746427659399698152980833521995072410399824083166883850733 : Int) * 91223942305956594704682081113664874847704033375742641298250975876893598335833856353731373296177937392412942731871470426496662310975020845) * (173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320 : Int) = (-42005218565779111367770038021469930475217844768226010433379738360721924105860492282030698537976248681810027491211721571281062483867315520335049849723360659668501 : Int) * 91223942305956594704682081113664874847704033375742641298250975876893598335833856353731373296177937392412942731871470426496662310975020845 * 3145871864316080497669046445315910668071516238213328916875782633509484234560992182219462238456079650216853680472379139286362233516687676591367737429062817153024 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P03LogY) * q11EdgeS003G005082P03LogP6) / ((1 : Rat) - (q11EdgeS003G005082P03LogY ^ 2))))) = N3.frac (-42005218565779111367770038021469930475217844768226010433379738360721924105860492282030698537976248681810027491211721571281062483867315520335049849723360659668501) (173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (862511828803 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-42005218565779111367770038021469930475217844768226010433379738360721924105860492282030698537976248681810027491211721571281062483867315520335049849723360659668501 : Int) * 862511828803 + (1 : Int) * 173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320) * (173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320 : Int) = (-42005218565578507797176105528540836681190114901384501669713251513188536881084124703445525321756683597201386486208381228210081946340411540057907579565437697687061 : Int) * 173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320 * 862511828803 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P03LogY) * q11EdgeS003G005082P03LogP6) / ((1 : Rat) - (q11EdgeS003G005082P03LogY ^ 2))))) + ((q11EdgeS003G005082P03LogUp - q11EdgeS003G005082P03LogDown) / q11EdgeS003G005082P03LogDown)) = N3.frac (-42005218565578507797176105528540836681190114901384501669713251513188536881084124703445525321756683597201386486208381228210081946340411540057907579565437697687061) (173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G005082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (16500754598368113267116313409078129457848872480557736437622837528516925134740311624724428473957479549591727488134465471339218410817892285587809139118047232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-42005218565578507797176105528540836681190114901384501669713251513188536881084124703445525321756683597201386486208381228210081946340411540057907579565437697687061 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320) * (16500754598368113267116313409078129457848872480557736437622837528516925134740311624724428473957479549591727488134465471339218410817892285587809139118047232000000000000000000000 : Int) = (18868973243838500443468071949030234282552040091352819031304475624906472979775686249146368028712612600085702553915922186235214045759110143432900582975745339981499675309292408827 : Int) * 173022952537384427371797554492375086743933393101733090428168044843021632900854570022070423115084380761926952425980852660749922843417822212525225558598454943416320 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P03LogY) * q11EdgeS003G005082P03LogP6) / ((1 : Rat) - (q11EdgeS003G005082P03LogY ^ 2))))) + ((q11EdgeS003G005082P03LogUp - q11EdgeS003G005082P03LogDown) / q11EdgeS003G005082P03LogDown)) + ((q11EdgeS003G005082P03LogK : Rat) * L2.hi)) = N3.frac (18868973243838500443468071949030234282552040091352819031304475624906472979775686249146368028712612600085702553915922186235214045759110143432900582975745339981499675309292408827) (16500754598368113267116313409078129457848872480557736437622837528516925134740311624724428473957479549591727488134465471339218410817892285587809139118047232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16500754598368113267116313409078129457848872480557736437622837528516925134740311624724428473957479549591727488134465471339218410817892285587809139118047232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1257315558631 : Int) * 16500754598368113267116313409078129457848872480557736437622837528516925134740311624724428473957479549591727488134465471339218410817892285587809139118047232000000000000000000000 ≤ (18868973243741293589257162070295048102346374550611287992873040061604157627274815633923764676507940980130173446462816650592330160394737541852984318919242441766480406213185220613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7534145130225698188010109583289856648864681365138312189437551809798576990393807191165019217382763773439646809159053340018748683250077824684220079524500917868985989985298546688 rfl
  have hInt115 : (18868973243741293589257162070295048102346374550611287992873040061604157627274815633923764676507940980130173446462816650592330160394737541852984318919242441766480406213185220613 : Int) * 1099511627776 < ((1257315558631 : Int)+1) * 16500754598368113267116313409078129457848872480557736437622837528516925134740311624724428473957479549591727488134465471339218410817892285587809139118047232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8966609468142415079106203825788272808984191115419424248185285718718348144346504433559409256574715776152080678975412131320469727567814460903589059593546314131014010014701453311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P03LogY) * q11EdgeS003G005082P03LogP6) / ((1 : Rat) - (q11EdgeS003G005082P03LogY ^ 2))))) + ((q11EdgeS003G005082P03LogK : Rat) * L2.lo))) = N3.frac (1257315558631) 1099511627776 := root129_rdn_cert (1257315558631 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16500754598368113267116313409078129457848872480557736437622837528516925134740311624724428473957479549591727488134465471339218410817892285587809139118047232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1257315558638 : Int)-1) * 16500754598368113267116313409078129457848872480557736437622837528516925134740311624724428473957479549591727488134465471339218410817892285587809139118047232000000000000000000000 < (18868973243838500443468071949030234282552040091352819031304475624906472979775686249146368028712612600085702553915922186235214045759110143432900582975745339981499675309292408827 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15409684044438859371475554173172069059923484633967223538684769856604508782523113813771179542492540143001762961375907939924140258452364953699507699273698940935572688134840778751 rfl
  have hInt119 : (18868973243838500443468071949030234282552040091352819031304475624906472979775686249146368028712612600085702553915922186235214045759110143432900582975745339981499675309292408827 : Int) * 1099511627776 ≤ (1257315558638 : Int) * 16500754598368113267116313409078129457848872480557736437622837528516925134740311624724428473957479549591727488134465471339218410817892285587809139118047232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1091070553929253895640759235906060397925387846590512898938067671912416352217197810953248931464939406589964526758557531415078152365527331888301439844348291064427311865159221248 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P03LogY) * q11EdgeS003G005082P03LogP6) / ((1 : Rat) - (q11EdgeS003G005082P03LogY ^ 2))))) + ((q11EdgeS003G005082P03LogUp - q11EdgeS003G005082P03LogDown) / q11EdgeS003G005082P03LogDown)) + ((q11EdgeS003G005082P03LogK : Rat) * L2.hi))) = N3.frac (1257315558638) 1099511627776 := root129_rup_cert (1257315558638 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G005082P03LogPositive.lo = N3.frac (1257315558631) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G005082P03LogPositive.hi = N3.frac (628657779319) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1257315558631 : Int) * 1099511627776 = (1257315558631 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G005082P03LogY) * q11EdgeS003G005082P03LogP6) / ((1 : Rat) - (q11EdgeS003G005082P03LogY ^ 2))))) + ((q11EdgeS003G005082P03LogK : Rat) * L2.lo))) = q11EdgeS003G005082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1257315558638 : Int) * 549755813888 = (628657779319 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G005082P03LogY * q11EdgeS003G005082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G005082P03LogY) * q11EdgeS003G005082P03LogP6) / ((1 : Rat) - (q11EdgeS003G005082P03LogY ^ 2))))) + ((q11EdgeS003G005082P03LogUp - q11EdgeS003G005082P03LogDown) / q11EdgeS003G005082P03LogDown)) + ((q11EdgeS003G005082P03LogK : Rat) * L2.hi))) = q11EdgeS003G005082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G005082P03LogValue : QI := ⟨((1257315558631 : Rat) / 1099511627776), ((628657779319 : Rat) / 549755813888)⟩
theorem q11EdgeS003G005082P03LogValue_exact : logI q11EdgeS003G005082P03LogArgument = q11EdgeS003G005082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G005082P03LogArgument q11EdgeS003G005082P03LogK q11EdgeS003G005082P03LogPositive q11EdgeS003G005082P03LogValue q11EdgeS003G005082P03LogK_exact q11EdgeS003G005082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P03LogArgument = N3.frac (499465610723861264177934065631416779281) (159177018889915356308905810570501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (159177018889915356308905810570501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159177018889915356308905810570501562499 rfl
  have hInt7 : (0 : Int) * 159177018889915356308905810570501562500 < (499465610723861264177934065631416779281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499465610723861264177934065631416779280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G005082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P03LogPositive.lo = N3.frac (1257315558631) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G005082P03LogPositive.hi = N3.frac (628657779319) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G005082P03LogValue.lo = N3.frac (1257315558631) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G005082P03LogValue.hi = N3.frac (628657779319) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1257315558631 : Int) * 1099511627776 = (1257315558631 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G005082P03LogPositive.lo = q11EdgeS003G005082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (628657779319 : Int) * 549755813888 = (628657779319 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G005082P03LogPositive.hi = q11EdgeS003G005082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G005082P03AtanMagnitude : Rat := ((7392386705893455197 : Rat) / 921302208750000000)
def q11EdgeS003G005082P03AtanReduced : Rat := ((921302208750000000 : Rat) / 7392386705893455197)
def q11EdgeS003G005082P03AtanRatio : Rat := ((921302208750000000 : Rat) / 7392386705893455197)
def q11EdgeS003G005082P03AtanDown : Rat := ((2141101657 : Rat) / 17179869184)
def q11EdgeS003G005082P03AtanUp : Rat := ((137030506049 : Rat) / 1099511627776)
def q11EdgeS003G005082P03AtanIndex : Nat := 0
theorem q11EdgeS003G005082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G005082P03AtanArgument = q11EdgeS003G005082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G005082P03AtanArgument = N3.frac (7392386705893455197) (921302208750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (921302208750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921302208749999999 rfl
  have hInt5 : (0 : Int) * 921302208750000000 ≤ (7392386705893455197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7392386705893455197 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G005082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G005082P03AtanMagnitude = N3.frac (7392386705893455197) (921302208750000000) := rfl
  have hInt8 : (921302208750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (921302208750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7392386705893455197 : Int) * 921302208750000000 = (7392386705893455197 : Int) * 921302208750000000 := rfl
  have hBridge11 : q11EdgeS003G005082P03AtanArgument = q11EdgeS003G005082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G005082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G005082P03AtanMagnitude = q11EdgeS003G005082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G005082P03AtanMagnitude = N3.frac (7392386705893455197) (921302208750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (921302208750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921302208749999999 rfl
  have hInt5 : (1 : Int) * 921302208750000000 < (7392386705893455197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6471084497143455196 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G005082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (921302208750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7392386705893455197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7392386705893455197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 921302208750000000 * (7392386705893455197 : Int) = (921302208750000000 : Int) * 1 * (7392386705893455197 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G005082P03AtanMagnitude) = N3.frac (921302208750000000) (7392386705893455197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G005082P03AtanReduced = N3.frac (921302208750000000) (7392386705893455197) := rfl
  have hInt14 : (7392386705893455197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7392386705893455197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (921302208750000000 : Int) * 7392386705893455197 = (921302208750000000 : Int) * 7392386705893455197 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G005082P03AtanMagnitude) = q11EdgeS003G005082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G005082P03AtanIndex_exact : atIdx q11EdgeS003G005082P03AtanReduced = q11EdgeS003G005082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G005082P03AtanReduced = N3.frac (921302208750000000) (7392386705893455197) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7392386705893455197 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7392386705893455196 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (921302208750000000 : Int) * 8 < (1 : Int) * 7392386705893455197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21969035893455196 rfl
  have hBridge13 : q11EdgeS003G005082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G005082P03AtanIndex]
theorem q11EdgeS003G005082P03AtanRatio_exact : (q11EdgeS003G005082P03AtanReduced - (q11EdgeS003G005082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G005082P03AtanReduced * ((q11EdgeS003G005082P03AtanIndex : Rat) / 4)) = q11EdgeS003G005082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G005082P03AtanReduced = N3.frac (921302208750000000) (7392386705893455197) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G005082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G005082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G005082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G005082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7392386705893455197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7392386705893455197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((921302208750000000 : Int) * 1 - (0 : Int) * 7392386705893455197) * (7392386705893455197 : Int) = (921302208750000000 : Int) * 7392386705893455197 * 1 := rfl
  have hBridge16 : (q11EdgeS003G005082P03AtanReduced - ((q11EdgeS003G005082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (921302208750000000) (7392386705893455197) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7392386705893455197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (921302208750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7392386705893455197 * 1 := rfl
  have hBridge22 : (q11EdgeS003G005082P03AtanReduced * ((q11EdgeS003G005082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G005082P03AtanReduced * ((q11EdgeS003G005082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7392386705893455197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7392386705893455197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (921302208750000000 : Int) * 1 * (7392386705893455197 : Int) = (921302208750000000 : Int) * 7392386705893455197 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082P03AtanReduced - ((q11EdgeS003G005082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P03AtanReduced * ((q11EdgeS003G005082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (921302208750000000) (7392386705893455197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G005082P03AtanRatio = N3.frac (921302208750000000) (7392386705893455197) := rfl
  have hInt35 : (7392386705893455197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7392386705893455197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (921302208750000000 : Int) * 7392386705893455197 = (921302208750000000 : Int) * 7392386705893455197 := rfl
  have hBridge38 : ((q11EdgeS003G005082P03AtanReduced - ((q11EdgeS003G005082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G005082P03AtanReduced * ((q11EdgeS003G005082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G005082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G005082P03AtanDown_exact : rdn q11EdgeS003G005082P03AtanRatio = q11EdgeS003G005082P03AtanDown := by
  have hBridge1 : q11EdgeS003G005082P03AtanRatio = N3.frac (921302208750000000) (7392386705893455197) := rfl
  have hInt2 : 0 < (7392386705893455197 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (137030506048 : Int) * 7392386705893455197 ≤ (921302208750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5248740623874468544 rfl
  have hInt4 : (921302208750000000 : Int) * 1099511627776 < ((137030506048 : Int)+1) * 7392386705893455197 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2143646082018986652 rfl
  have hBridge5 : (rdn q11EdgeS003G005082P03AtanRatio) = N3.frac (137030506048) 1099511627776 := root129_rdn_cert (137030506048 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137030506048 : Int) * 17179869184 = (2141101657 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G005082P03AtanRatio) = q11EdgeS003G005082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G005082P03AtanUp_exact : rup q11EdgeS003G005082P03AtanRatio = q11EdgeS003G005082P03AtanUp := by
  have hBridge1 : q11EdgeS003G005082P03AtanRatio = N3.frac (921302208750000000) (7392386705893455197) := rfl
  have hInt2 : 0 < (7392386705893455197 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((137030506049 : Int)-1) * 7392386705893455197 < (921302208750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5248740623874468543 rfl
  have hInt4 : (921302208750000000 : Int) * 1099511627776 ≤ (137030506049 : Int) * 7392386705893455197 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2143646082018986653 rfl
  have hBridge5 : (rup q11EdgeS003G005082P03AtanRatio) = N3.frac (137030506049) 1099511627776 := root129_rup_cert (137030506049 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G005082P03AtanUp = N3.frac (137030506049) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (137030506049 : Int) * 1099511627776 = (137030506049 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G005082P03AtanRatio) = q11EdgeS003G005082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G005082P03AtanH0 : Rat := ((7720905379404069185032081444546549125691596939279970265100430138031337751047528782361298285366436889228853 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS003G005082P03AtanH1 : Rat := ((8683988971991598742917758591060176321738142392609730256085381437897772217042951075963 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS003G005082P03AtanH2 : Rat := ((17622408385329630474792926327587630979970986496611927823399128533 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS003G005082P03AtanH3 : Rat := ((8521255358192081755398729938299484657164639 : Rat) / (693 * 2 ^ 136))
def q11EdgeS003G005082P03AtanH4 : Rat := ((3205368110222407773575 : Rat) / (99 * 2 ^ 68))
def q11EdgeS003G005082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G005082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G005082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G005082P03AtanP1 : Rat := ((4584316305608145649 : Rat) / (1 * 2 ^ 68))
def q11EdgeS003G005082P03AtanP2 : Rat := ((21015955989864717054420855020397631201 : Rat) / (1 * 2 ^ 136))
def q11EdgeS003G005082P03AtanP3 : Rat := ((96343789722279999331604813777312107493635657969794794449 : Rat) / (1 * 2 ^ 204))
def q11EdgeS003G005082P03AtanP4 : Rat := ((441670406167930679239040549569058909143114243647608294282257068612008702401 : Rat) / (1 * 2 ^ 272))
def q11EdgeS003G005082P03AtanP5 : Rat := ((2024756844700217116748348389858434621845284206251544623315608225263601427394684509820304003249 : Rat) / (1 * 2 ^ 340))
def q11EdgeS003G005082P03AtanP6 : Rat := ((9282125818050905230736947854354351579930408315304108889301121410266772042609396954840419052526079326378161213601 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS003G005082P03AtanH6_exact : hsum (-q11EdgeS003G005082P03AtanDown ^ 2) 6 0 = q11EdgeS003G005082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2141101657 : Int) * (2141101657 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (4584316305608145649 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03AtanDown ^ 2) = (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) := pow_two q11EdgeS003G005082P03AtanDown
  have hBridge8 : (q11EdgeS003G005082P03AtanDown ^ 2) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P03AtanDown ^ 2)) = N3.frac (-4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G005082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G005082P03AtanH5_exact : hsum (-q11EdgeS003G005082P03AtanDown ^ 2) 5 1 = q11EdgeS003G005082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2141101657 : Int) * (2141101657 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (4584316305608145649 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03AtanDown ^ 2) = (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) := pow_two q11EdgeS003G005082P03AtanDown
  have hBridge8 : (q11EdgeS003G005082P03AtanDown ^ 2) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P03AtanDown ^ 2)) = N3.frac (-4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4584316305608145649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH6)) = q11EdgeS003G005082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P03AtanDown ^ 2) 5 0 q11EdgeS003G005082P03AtanH6 q11EdgeS003G005082P03AtanH5 q11EdgeS003G005082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_0b8cb057bd4a66ca : q11EdgeS003G005082P03AtanH4 = N3.frac (3205368110222407773575) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P03AtanH4_exact : hsum (-q11EdgeS003G005082P03AtanDown ^ 2) 4 2 = q11EdgeS003G005082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2141101657 : Int) * (2141101657 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (4584316305608145649 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03AtanDown ^ 2) = (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) := pow_two q11EdgeS003G005082P03AtanDown
  have hBridge8 : (q11EdgeS003G005082P03AtanDown ^ 2) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P03AtanDown ^ 2)) = N3.frac (-4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P03AtanH4 = N3.frac (3205368110222407773575) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_0b8cb057bd4a66ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4584316305608145649 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-4584316305608145649 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH5) = N3.frac (-4584316305608145649) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-4584316305608145649 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3205368110222407773575 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH5)) = N3.frac (3205368110222407773575) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3205368110222407773575 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3205368110222407773575 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH5)) = q11EdgeS003G005082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P03AtanDown ^ 2) 4 1 q11EdgeS003G005082P03AtanH5 q11EdgeS003G005082P03AtanH4 q11EdgeS003G005082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_acfcc08d297d42a9 : q11EdgeS003G005082P03AtanH3 = N3.frac (8521255358192081755398729938299484657164639) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P03AtanH3_exact : hsum (-q11EdgeS003G005082P03AtanDown ^ 2) 3 3 = q11EdgeS003G005082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2141101657 : Int) * (2141101657 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (4584316305608145649 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03AtanDown ^ 2) = (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) := pow_two q11EdgeS003G005082P03AtanDown
  have hBridge8 : (q11EdgeS003G005082P03AtanDown ^ 2) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P03AtanDown ^ 2)) = N3.frac (-4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P03AtanH3 = N3.frac (8521255358192081755398729938299484657164639) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_acfcc08d297d42a9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P03AtanH4 = N3.frac (3205368110222407773575) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_0b8cb057bd4a66ca
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4584316305608145649 : Int) * (3205368110222407773575 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-14694421293168951802433730350178413425175 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH4) = N3.frac (-14694421293168951802433730350178413425175) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-14694421293168951802433730350178413425175 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8521255358192081755398729938299484657164639 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH4)) = N3.frac (8521255358192081755398729938299484657164639) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8521255358192081755398729938299484657164639 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8521255358192081755398729938299484657164639 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH4)) = q11EdgeS003G005082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P03AtanDown ^ 2) 3 2 q11EdgeS003G005082P03AtanH4 q11EdgeS003G005082P03AtanH3 q11EdgeS003G005082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ae692d0f41043c4d : q11EdgeS003G005082P03AtanH2 = N3.frac (17622408385329630474792926327587630979970986496611927823399128533) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P03AtanH2_exact : hsum (-q11EdgeS003G005082P03AtanDown ^ 2) 2 4 = q11EdgeS003G005082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2141101657 : Int) * (2141101657 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (4584316305608145649 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03AtanDown ^ 2) = (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) := pow_two q11EdgeS003G005082P03AtanDown
  have hBridge8 : (q11EdgeS003G005082P03AtanDown ^ 2) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P03AtanDown ^ 2)) = N3.frac (-4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P03AtanH2 = N3.frac (17622408385329630474792926327587630979970986496611927823399128533) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_ae692d0f41043c4d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P03AtanH3 = N3.frac (8521255358192081755398729938299484657164639) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_acfcc08d297d42a9
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4584316305608145649 : Int) * (8521255358192081755398729938299484657164639 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-39064129882810740083269870458235991359040059690335826884505711 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH3) = N3.frac (-39064129882810740083269870458235991359040059690335826884505711) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-39064129882810740083269870458235991359040059690335826884505711 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17622408385329630474792926327587630979970986496611927823399128533 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH3)) = N3.frac (17622408385329630474792926327587630979970986496611927823399128533) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17622408385329630474792926327587630979970986496611927823399128533 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17622408385329630474792926327587630979970986496611927823399128533 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH3)) = q11EdgeS003G005082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P03AtanDown ^ 2) 2 3 q11EdgeS003G005082P03AtanH3 q11EdgeS003G005082P03AtanH2 q11EdgeS003G005082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5fade839f02a8402 : q11EdgeS003G005082P03AtanH1 = N3.frac (8683988971991598742917758591060176321738142392609730256085381437897772217042951075963) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P03AtanH1_exact : hsum (-q11EdgeS003G005082P03AtanDown ^ 2) 1 5 = q11EdgeS003G005082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2141101657 : Int) * (2141101657 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (4584316305608145649 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03AtanDown ^ 2) = (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) := pow_two q11EdgeS003G005082P03AtanDown
  have hBridge8 : (q11EdgeS003G005082P03AtanDown ^ 2) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P03AtanDown ^ 2)) = N3.frac (-4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P03AtanH1 = N3.frac (8683988971991598742917758591060176321738142392609730256085381437897772217042951075963) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_5fade839f02a8402
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P03AtanH2 = N3.frac (17622408385329630474792926327587630979970986496611927823399128533) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_ae692d0f41043c4d
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4584316305608145649 : Int) * (17622408385329630474792926327587630979970986496611927823399128533 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-80786694104952338769657433866246870339904088270039849562444082603924850972735702917 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH2) = N3.frac (-80786694104952338769657433866246870339904088270039849562444082603924850972735702917) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-80786694104952338769657433866246870339904088270039849562444082603924850972735702917 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8683988971991598742917758591060176321738142392609730256085381437897772217042951075963 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH2)) = N3.frac (8683988971991598742917758591060176321738142392609730256085381437897772217042951075963) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8683988971991598742917758591060176321738142392609730256085381437897772217042951075963 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8683988971991598742917758591060176321738142392609730256085381437897772217042951075963 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH2)) = q11EdgeS003G005082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P03AtanDown ^ 2) 1 4 q11EdgeS003G005082P03AtanH2 q11EdgeS003G005082P03AtanH1 q11EdgeS003G005082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_22e32a231ffd2652 : q11EdgeS003G005082P03AtanH0 = N3.frac (7720905379404069185032081444546549125691596939279970265100430138031337751047528782361298285366436889228853) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P03AtanH0_exact : hsum (-q11EdgeS003G005082P03AtanDown ^ 2) 0 6 = q11EdgeS003G005082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hInt2 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2141101657 : Int) * (2141101657 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (4584316305608145649 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G005082P03AtanDown ^ 2) = (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) := pow_two q11EdgeS003G005082P03AtanDown
  have hBridge8 : (q11EdgeS003G005082P03AtanDown ^ 2) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G005082P03AtanDown ^ 2)) = N3.frac (-4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G005082P03AtanH0 = N3.frac (7720905379404069185032081444546549125691596939279970265100430138031337751047528782361298285366436889228853) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_22e32a231ffd2652
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G005082P03AtanH1 = N3.frac (8683988971991598742917758591060176321738142392609730256085381437897772217042951075963) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_5fade839f02a8402
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4584316305608145649 : Int) * (8683988971991598742917758591060176321738142392609730256085381437897772217042951075963 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-39810152242022404549456057623110297999904708638090373328032096808201082591728893383442228819681766934987 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH1) = N3.frac (-39810152242022404549456057623110297999904708638090373328032096808201082591728893383442228819681766934987) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-39810152242022404549456057623110297999904708638090373328032096808201082591728893383442228819681766934987 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7720905379404069185032081444546549125691596939279970265100430138031337751047528782361298285366436889228853 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH1)) = N3.frac (7720905379404069185032081444546549125691596939279970265100430138031337751047528782361298285366436889228853) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7720905379404069185032081444546549125691596939279970265100430138031337751047528782361298285366436889228853 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7720905379404069185032081444546549125691596939279970265100430138031337751047528782361298285366436889228853 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G005082P03AtanDown ^ 2)) * q11EdgeS003G005082P03AtanH1)) = q11EdgeS003G005082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G005082P03AtanDown ^ 2) 0 5 q11EdgeS003G005082P03AtanH1 q11EdgeS003G005082P03AtanH0 q11EdgeS003G005082P03AtanH1_exact hBridge33
theorem q11EdgeS003G005082P03AtanP0_exact : (q11EdgeS003G005082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G005082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G005082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G005082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_dd77ec592db3a460 : q11EdgeS003G005082P03AtanP1 = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P03AtanP1_exact : (q11EdgeS003G005082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G005082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G005082P03AtanP1 = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_dd77ec592db3a460
  have hBridge2 : q11EdgeS003G005082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2141101657 : Int) * (2141101657 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (4584316305608145649 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P03AtanDown ^ 2) = (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) := pow_two q11EdgeS003G005082P03AtanDown
  have hBridge10 : (q11EdgeS003G005082P03AtanDown ^ 2) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4584316305608145649 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (4584316305608145649 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P03AtanP0 * (q11EdgeS003G005082P03AtanDown ^ 2)) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4584316305608145649 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (4584316305608145649 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P03AtanP0 * (q11EdgeS003G005082P03AtanDown ^ 2)) = q11EdgeS003G005082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P03AtanDown ^ 2) 0 q11EdgeS003G005082P03AtanP0 q11EdgeS003G005082P03AtanP1 q11EdgeS003G005082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4b9d6e7cd72d7593 : q11EdgeS003G005082P03AtanP2 = N3.frac (21015955989864717054420855020397631201) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P03AtanP2_exact : (q11EdgeS003G005082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G005082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G005082P03AtanP2 = N3.frac (21015955989864717054420855020397631201) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_4b9d6e7cd72d7593
  have hBridge2 : q11EdgeS003G005082P03AtanP1 = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_dd77ec592db3a460
  have hBridge3 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2141101657 : Int) * (2141101657 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (4584316305608145649 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P03AtanDown ^ 2) = (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) := pow_two q11EdgeS003G005082P03AtanDown
  have hBridge10 : (q11EdgeS003G005082P03AtanDown ^ 2) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4584316305608145649 : Int) * (4584316305608145649 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (21015955989864717054420855020397631201 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P03AtanP1 * (q11EdgeS003G005082P03AtanDown ^ 2)) = N3.frac (21015955989864717054420855020397631201) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21015955989864717054420855020397631201 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (21015955989864717054420855020397631201 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P03AtanP1 * (q11EdgeS003G005082P03AtanDown ^ 2)) = q11EdgeS003G005082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P03AtanDown ^ 2) 1 q11EdgeS003G005082P03AtanP1 q11EdgeS003G005082P03AtanP2 q11EdgeS003G005082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0bf22718119c30fd : q11EdgeS003G005082P03AtanP3 = N3.frac (96343789722279999331604813777312107493635657969794794449) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P03AtanP3_exact : (q11EdgeS003G005082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G005082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G005082P03AtanP3 = N3.frac (96343789722279999331604813777312107493635657969794794449) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_0bf22718119c30fd
  have hBridge2 : q11EdgeS003G005082P03AtanP2 = N3.frac (21015955989864717054420855020397631201) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_4b9d6e7cd72d7593
  have hBridge3 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2141101657 : Int) * (2141101657 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (4584316305608145649 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P03AtanDown ^ 2) = (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) := pow_two q11EdgeS003G005082P03AtanDown
  have hBridge10 : (q11EdgeS003G005082P03AtanDown ^ 2) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21015955989864717054420855020397631201 : Int) * (4584316305608145649 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (96343789722279999331604813777312107493635657969794794449 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P03AtanP2 * (q11EdgeS003G005082P03AtanDown ^ 2)) = N3.frac (96343789722279999331604813777312107493635657969794794449) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (96343789722279999331604813777312107493635657969794794449 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (96343789722279999331604813777312107493635657969794794449 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P03AtanP2 * (q11EdgeS003G005082P03AtanDown ^ 2)) = q11EdgeS003G005082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P03AtanDown ^ 2) 2 q11EdgeS003G005082P03AtanP2 q11EdgeS003G005082P03AtanP3 q11EdgeS003G005082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0971321633d03c31 : q11EdgeS003G005082P03AtanP4 = N3.frac (441670406167930679239040549569058909143114243647608294282257068612008702401) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P03AtanP4_exact : (q11EdgeS003G005082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G005082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G005082P03AtanP4 = N3.frac (441670406167930679239040549569058909143114243647608294282257068612008702401) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_0971321633d03c31
  have hBridge2 : q11EdgeS003G005082P03AtanP3 = N3.frac (96343789722279999331604813777312107493635657969794794449) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_0bf22718119c30fd
  have hBridge3 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2141101657 : Int) * (2141101657 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (4584316305608145649 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P03AtanDown ^ 2) = (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) := pow_two q11EdgeS003G005082P03AtanDown
  have hBridge10 : (q11EdgeS003G005082P03AtanDown ^ 2) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (96343789722279999331604813777312107493635657969794794449 : Int) * (4584316305608145649 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (441670406167930679239040549569058909143114243647608294282257068612008702401 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P03AtanP3 * (q11EdgeS003G005082P03AtanDown ^ 2)) = N3.frac (441670406167930679239040549569058909143114243647608294282257068612008702401) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (441670406167930679239040549569058909143114243647608294282257068612008702401 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (441670406167930679239040549569058909143114243647608294282257068612008702401 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P03AtanP3 * (q11EdgeS003G005082P03AtanDown ^ 2)) = q11EdgeS003G005082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P03AtanDown ^ 2) 3 q11EdgeS003G005082P03AtanP3 q11EdgeS003G005082P03AtanP4 q11EdgeS003G005082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_58d29ce7399db78e : q11EdgeS003G005082P03AtanP5 = N3.frac (2024756844700217116748348389858434621845284206251544623315608225263601427394684509820304003249) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P03AtanP5_exact : (q11EdgeS003G005082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G005082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G005082P03AtanP5 = N3.frac (2024756844700217116748348389858434621845284206251544623315608225263601427394684509820304003249) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_58d29ce7399db78e
  have hBridge2 : q11EdgeS003G005082P03AtanP4 = N3.frac (441670406167930679239040549569058909143114243647608294282257068612008702401) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_0971321633d03c31
  have hBridge3 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2141101657 : Int) * (2141101657 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (4584316305608145649 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P03AtanDown ^ 2) = (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) := pow_two q11EdgeS003G005082P03AtanDown
  have hBridge10 : (q11EdgeS003G005082P03AtanDown ^ 2) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (441670406167930679239040549569058909143114243647608294282257068612008702401 : Int) * (4584316305608145649 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (2024756844700217116748348389858434621845284206251544623315608225263601427394684509820304003249 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P03AtanP4 * (q11EdgeS003G005082P03AtanDown ^ 2)) = N3.frac (2024756844700217116748348389858434621845284206251544623315608225263601427394684509820304003249) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2024756844700217116748348389858434621845284206251544623315608225263601427394684509820304003249 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (2024756844700217116748348389858434621845284206251544623315608225263601427394684509820304003249 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P03AtanP4 * (q11EdgeS003G005082P03AtanDown ^ 2)) = q11EdgeS003G005082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P03AtanDown ^ 2) 4 q11EdgeS003G005082P03AtanP4 q11EdgeS003G005082P03AtanP5 q11EdgeS003G005082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9405647776e4cce2 : q11EdgeS003G005082P03AtanP6 = N3.frac (9282125818050905230736947854354351579930408315304108889301121410266772042609396954840419052526079326378161213601) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P03AtanP6_exact : (q11EdgeS003G005082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G005082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G005082P03AtanP6 = N3.frac (9282125818050905230736947854354351579930408315304108889301121410266772042609396954840419052526079326378161213601) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_9405647776e4cce2
  have hBridge2 : q11EdgeS003G005082P03AtanP5 = N3.frac (2024756844700217116748348389858434621845284206251544623315608225263601427394684509820304003249) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_58d29ce7399db78e
  have hBridge3 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hInt4 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2141101657 : Int) * (2141101657 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (4584316305608145649 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G005082P03AtanDown ^ 2) = (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanDown) := pow_two q11EdgeS003G005082P03AtanDown
  have hBridge10 : (q11EdgeS003G005082P03AtanDown ^ 2) = N3.frac (4584316305608145649) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2024756844700217116748348389858434621845284206251544623315608225263601427394684509820304003249 : Int) * (4584316305608145649 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (9282125818050905230736947854354351579930408315304108889301121410266772042609396954840419052526079326378161213601 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G005082P03AtanP5 * (q11EdgeS003G005082P03AtanDown ^ 2)) = N3.frac (9282125818050905230736947854354351579930408315304108889301121410266772042609396954840419052526079326378161213601) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9282125818050905230736947854354351579930408315304108889301121410266772042609396954840419052526079326378161213601 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (9282125818050905230736947854354351579930408315304108889301121410266772042609396954840419052526079326378161213601 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G005082P03AtanP5 * (q11EdgeS003G005082P03AtanDown ^ 2)) = q11EdgeS003G005082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G005082P03AtanDown ^ 2) 5 q11EdgeS003G005082P03AtanP5 q11EdgeS003G005082P03AtanP6 q11EdgeS003G005082P03AtanP5_exact hBridge19
def q11EdgeS003G005082P03AtanSeries : QI := ⟨((63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383 : Rat) / (45045 * 2 ^ 442)), ((63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS003G005082P03AtanShifted : QI := ⟨((63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383 : Rat) / (45045 * 2 ^ 442)), ((63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS003G005082P03AtanPositive : QI := ⟨((14117096806257251789820106421566110584114349556931833654050671601159828696606528046058945631996293520312454508251695285408838991666496314721138422531203 : Rat) / (859165191650390625 * 2 ^ 442)), ((14117096806268753034024251090124540731273952215912917315769745191804841726872622328126587016156833151127410016289693755648141546123854832393283887741821 : Rat) / (859165191650390625 * 2 ^ 442))⟩
def q11EdgeS003G005082P03AtanValue : QI := ⟨((1590781245689 : Rat) / 1099511627776), ((1590781245691 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_7bb663d29eadd65d : q11EdgeS003G005082P03AtanSeries.lo = N3.frac (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_328b2133f0c0aee8 : q11EdgeS003G005082P03AtanSeries.hi = N3.frac (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P03AtanSeries_exact : atser q11EdgeS003G005082P03AtanRatio = q11EdgeS003G005082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G005082P03AtanRatio q11EdgeS003G005082P03AtanDown q11EdgeS003G005082P03AtanUp q11EdgeS003G005082P03AtanH0 q11EdgeS003G005082P03AtanP6 q11EdgeS003G005082P03AtanSeries
    q11EdgeS003G005082P03AtanDown_exact q11EdgeS003G005082P03AtanUp_exact q11EdgeS003G005082P03AtanH0_exact q11EdgeS003G005082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P03AtanDown = N3.frac (2141101657) (17179869184) := rfl
  have hBridge5 : q11EdgeS003G005082P03AtanUp = N3.frac (137030506049) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G005082P03AtanH0 = N3.frac (7720905379404069185032081444546549125691596939279970265100430138031337751047528782361298285366436889228853) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_22e32a231ffd2652
  have hBridge7 : q11EdgeS003G005082P03AtanP6 = N3.frac (9282125818050905230736947854354351579930408315304108889301121410266772042609396954840419052526079326378161213601) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_9405647776e4cce2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (17179869184 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17179869183 rfl
  have hInt10 : (0 : Int) * 17179869184 ≤ (2141101657 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2141101657 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G005082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (2141101657 : Int) * (7720905379404069185032081444546549125691596939279970265100430138031337751047528782361298285366436889228853 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (16531243301382266204614829179077569946650179477668472721517260239951635976694517361668968131469336875713822610509421 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanH0) = N3.frac (16531243301382266204614829179077569946650179477668472721517260239951635976694517361668968131469336875713822610509421) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2141101657 : Int) * (9282125818050905230736947854354351579930408315304108889301121410266772042609396954840419052526079326378161213601 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (19873974969511273699880846382080696832949565188584206001791060623480362432472254423779575403937958481421724783054232036857 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanP6) = N3.frac (19873974969511273699880846382080696832949565188584206001791060623480362432472254423779575403937958481421724783054232036857) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (19873974969511273699880846382080696832949565188584206001791060623480362432472254423779575403937958481421724783054232036857 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (19873974969511273699880846382080696832949565188584206001791060623480362432472254423779575403937958481421724783054232036857 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanP6) / (13 : Rat)) = N3.frac (19873974969511273699880846382080696832949565188584206001791060623480362432472254423779575403937958481421724783054232036857) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((16531243301382266204614829179077569946650179477668472721517260239951635976694517361668968131469336875713822610509421 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (19873974969511273699880846382080696832949565188584206001791060623480362432472254423779575403937958481421724783054232036857 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanH0) - ((q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanP6) / (13 : Rat))) = N3.frac (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((16531243301382266204614829179077569946650179477668472721517260239951635976694517361668968131469336875713822610509421 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (19873974969511273699880846382080696832949565188584206001791060623480362432472254423779575403937958481421724783054232036857 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (63429103795440264104253884188037004738929547681371857406671967604905030881918183606979069788678586927089224596531556408854377414792771393 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanH0) + ((q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanP6) / (13 : Rat))) = N3.frac (63429103795440264104253884188037004738929547681371857406671967604905030881918183606979069788678586927089224596531556408854377414792771393) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((137030506049 : Int) * 17179869184 - (2141101657 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := rfl
  have hBridge43 : (q11EdgeS003G005082P03AtanUp - q11EdgeS003G005082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((63429103795440264104253884188037004738929547681371857406671967604905030881918183606979069788678586927089224596531556408854377414792771393 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 442 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanH0) + ((q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P03AtanUp - q11EdgeS003G005082P03AtanDown)) = N3.frac (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G005082P03AtanSeries.lo = N3.frac (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_7bb663d29eadd65d
  have hBridge52 : q11EdgeS003G005082P03AtanSeries.hi = N3.frac (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_328b2133f0c0aee8
  have hInt53 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanH0) - ((q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanP6) / (13 : Rat))) = q11EdgeS003G005082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanH0) + ((q11EdgeS003G005082P03AtanDown * q11EdgeS003G005082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G005082P03AtanUp - q11EdgeS003G005082P03AtanDown)) = q11EdgeS003G005082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b1694751aa5164ae : q11EdgeS003G005082P03AtanShifted.lo = N3.frac (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_036ae3ecf7240866 : q11EdgeS003G005082P03AtanShifted.hi = N3.frac (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P03AtanShifted_exact : atanS q11EdgeS003G005082P03AtanReduced = q11EdgeS003G005082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G005082P03AtanReduced q11EdgeS003G005082P03AtanRatio q11EdgeS003G005082P03AtanIndex q11EdgeS003G005082P03AtanSeries q11EdgeS003G005082P03AtanShifted
    q11EdgeS003G005082P03AtanIndex_exact q11EdgeS003G005082P03AtanRatio_exact q11EdgeS003G005082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P03AtanSeries.lo = N3.frac (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_7bb663d29eadd65d
  have hBridge5 : q11EdgeS003G005082P03AtanSeries.hi = N3.frac (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_328b2133f0c0aee8
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383 : Int) * 1) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383 : Int) * 1 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G005082P03AtanSeries.lo) = N3.frac (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073 : Int) * 1) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073 : Int) * 1 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G005082P03AtanSeries.hi) = N3.frac (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G005082P03AtanShifted.lo = N3.frac (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b1694751aa5164ae
  have hBridge17 : q11EdgeS003G005082P03AtanShifted.hi = N3.frac (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_036ae3ecf7240866
  have hInt18 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G005082P03AtanSeries.lo) = q11EdgeS003G005082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G005082P03AtanSeries.hi) = q11EdgeS003G005082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G005082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2df364fa463172f5 : q11EdgeS003G005082P03AtanPositive.lo = N3.frac (14117096806257251789820106421566110584114349556931833654050671601159828696606528046058945631996293520312454508251695285408838991666496314721138422531203) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d960c97bd0ad44d6 : q11EdgeS003G005082P03AtanPositive.hi = N3.frac (14117096806268753034024251090124540731273952215912917315769745191804841726872622328126587016156833151127410016289693755648141546123854832393283887741821) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS003G005082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G005082P03AtanPositive_exact : atanP q11EdgeS003G005082P03AtanMagnitude = q11EdgeS003G005082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G005082P03AtanMagnitude q11EdgeS003G005082P03AtanReduced q11EdgeS003G005082P03AtanShifted q11EdgeS003G005082P03AtanPositive
    q11EdgeS003G005082P03AtanReduced_exact q11EdgeS003G005082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P03AtanMagnitude = N3.frac (7392386705893455197) (921302208750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (921302208750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921302208749999999 rfl
  have hInt7 : (1 : Int) * 921302208750000000 < (7392386705893455197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6471084497143455196 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G005082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G005082P03AtanShifted.lo = N3.frac (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b1694751aa5164ae
  have hBridge24 : q11EdgeS003G005082P03AtanShifted.hi = N3.frac (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_036ae3ecf7240866
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) - (63429103795905533887287583377721208255341050360888583796423937097446859084779677495514064235126956426843239830999677442380427058149259073 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (14117096806257251789820106421566110584114349556931833654050671601159828696606528046058945631996293520312454508251695285408838991666496314721138422531203 : Int) * 100000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P03AtanShifted.hi) = N3.frac (14117096806257251789820106421566110584114349556931833654050671601159828696606528046058945631996293520312454508251695285408838991666496314721138422531203) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) - (63429103795302537457715171061296830473501728452319516919915079057312618831797464695322037065521794469539934544255303856107811586777352383 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) = (14117096806268753034024251090124540731273952215912917315769745191804841726872622328126587016156833151127410016289693755648141546123854832393283887741821 : Int) * 200000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P03AtanShifted.lo) = N3.frac (14117096806268753034024251090124540731273952215912917315769745191804841726872622328126587016156833151127410016289693755648141546123854832393283887741821) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G005082P03AtanPositive.lo = N3.frac (14117096806257251789820106421566110584114349556931833654050671601159828696606528046058945631996293520312454508251695285408838991666496314721138422531203) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_2df364fa463172f5
  have hBridge46 : q11EdgeS003G005082P03AtanPositive.hi = N3.frac (14117096806268753034024251090124540731273952215912917315769745191804841726872622328126587016156833151127410016289693755648141546123854832393283887741821) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_d960c97bd0ad44d6
  have hInt47 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (14117096806257251789820106421566110584114349556931833654050671601159828696606528046058945631996293520312454508251695285408838991666496314721138422531203 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (14117096806257251789820106421566110584114349556931833654050671601159828696606528046058945631996293520312454508251695285408838991666496314721138422531203 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G005082P03AtanShifted.hi) = q11EdgeS003G005082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (14117096806268753034024251090124540731273952215912917315769745191804841726872622328126587016156833151127410016289693755648141546123854832393283887741821 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) = (14117096806268753034024251090124540731273952215912917315769745191804841726872622328126587016156833151127410016289693755648141546123854832393283887741821 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G005082P03AtanShifted.lo) = q11EdgeS003G005082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G005082P03AtanValue_exact : atanI q11EdgeS003G005082P03AtanArgument = q11EdgeS003G005082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G005082P03AtanArgument q11EdgeS003G005082P03AtanMagnitude q11EdgeS003G005082P03AtanPositive q11EdgeS003G005082P03AtanValue
    q11EdgeS003G005082P03AtanMagnitude_exact q11EdgeS003G005082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P03AtanArgument = N3.frac (7392386705893455197) (921302208750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (921302208750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921302208749999999 rfl
  have hInt7 : (0 : Int) * 921302208750000000 ≤ (7392386705893455197 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7392386705893455197 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G005082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G005082P03AtanPositive.lo = N3.frac (14117096806257251789820106421566110584114349556931833654050671601159828696606528046058945631996293520312454508251695285408838991666496314721138422531203) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_2df364fa463172f5
  have hBridge10 : q11EdgeS003G005082P03AtanPositive.hi = N3.frac (14117096806268753034024251090124540731273952215912917315769745191804841726872622328126587016156833151127410016289693755648141546123854832393283887741821) (((859165191650390625 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_d960c97bd0ad44d6
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1590781245689 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) ≤ (14117096806257251789820106421566110584114349556931833654050671601159828696606528046058945631996293520312454508251695285408838991666496314721138422531203 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2127523093114565524107526247495693751024976022516536599096526026526830496443565010555029706802522497956668291264713297290392297833698473099884681494528 rfl
  have hInt13 : (14117096806257251789820106421566110584114349556931833654050671601159828696606528046058945631996293520312454508251695285408838991666496314721138422531203 : Int) * 1099511627776 < ((1590781245689 : Int)+1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7629891467172317706338541480998462922513641794694686653134274966347045816845841723025880224678803071996221325747507319353056213039901526900115318505471 rfl
  have hBridge14 : (rdn q11EdgeS003G005082P03AtanPositive.lo) = N3.frac (1590781245689) 1099511627776 := root129_rdn_cert (1590781245689 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1590781245691 : Int)-1) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) < (14117096806268753034024251090124540731273952215912917315769745191804841726872622328126587016156833151127410016289693755648141546123854832393283887741821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5015860269176072466132996989647479523155480694482455423697087718256632681232623512350792559231017015880528748065936583012091933879221221083260540420095 rfl
  have hInt17 : (14117096806268753034024251090124540731273952215912917315769745191804841726872622328126587016156833151127410016289693755648141546123854832393283887741821 : Int) * 1099511627776 ≤ (1590781245691 : Int) * ((859165191650390625 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4741554291110810764313070738846677150383137122728767828533713274617243632056783221230117372250308554072360868946284033631356576994378778916739459579904 rfl
  have hBridge18 : (rup q11EdgeS003G005082P03AtanPositive.hi) = N3.frac (1590781245691) 1099511627776 := root129_rup_cert (1590781245691 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G005082P03AtanValue.lo = N3.frac (1590781245689) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G005082P03AtanValue.hi = N3.frac (1590781245691) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1590781245689 : Int) * 1099511627776 = (1590781245689 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G005082P03AtanPositive.lo) = q11EdgeS003G005082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1590781245691 : Int) * 1099511627776 = (1590781245691 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G005082P03AtanPositive.hi) = q11EdgeS003G005082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G005082P03 : EV := ⟨⟨((-119791788275 : Rat) / 274877906944), ((-119791788273 : Rat) / 274877906944)⟩, ⟨((1257315558631 : Rat) / 2199023255552), ((628657779319 : Rat) / 1099511627776)⟩, ⟨((1590781245689 : Rat) / 1099511627776), ((1590781245691 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G005082P03AtU_exact : edge q11EdgeS003G005082P03U q11EdgeS003G005082Y = q11EdgeS003G005082P03 := by
  refine q11Edge082_exact q11EdgeS003G005082P03U q11EdgeS003G005082Y q11EdgeS003G005082P03LogArgument q11EdgeS003G005082P03AtanArgument q11EdgeS003G005082P03LogValue q11EdgeS003G005082P03AtanValue q11EdgeS003G005082P03
    q11EdgeS003G005082P03LogArgument_exact q11EdgeS003G005082P03AtanArgument_exact q11EdgeS003G005082P03LogValue_exact q11EdgeS003G005082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G005082P03U = N3.frac (22177160117680365591) (12616537515892201250) := rfl
  have hBridge5 : q11EdgeS003G005082Y = N3.frac (2211125301000000) (10093230012713761) := rfl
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
  have hInt17 : 0 < (12616537515892201250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12616537515892201249 rfl
  have hInt18 : (0 : Int) * 12616537515892201250 ≤ (22177160117680365591 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22177160117680365591 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G005082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10093230012713761 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10093230012713760 rfl
  have hInt22 : (0 : Int) * 10093230012713761 ≤ (2211125301000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2211125301000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G005082P03LogValue.lo = N3.frac (1257315558631) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G005082P03LogValue.hi = N3.frac (628657779319) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1257315558631 : Int) * (2199023255552 : Int) = (1257315558631 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P03LogValue.lo) = N3.frac (1257315558631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (628657779319 : Int) * (1099511627776 : Int) = (628657779319 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P03LogValue.hi) = N3.frac (628657779319) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G005082P03AtanValue.lo = N3.frac (1590781245689) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G005082P03AtanValue.hi = N3.frac (1590781245691) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1257315558631 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-941707696921 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P03LogValue.lo) - (1 : Rat)) = N3.frac (-941707696921) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (12616537515892201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (22177160117680365591 : Int) * (-941707696921 : Int) * (27744059401991211330662563840000 : Int) = (-20884402378669030413521905045311 : Int) * 12616537515892201250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P03LogValue.lo) - (1 : Rat))) = N3.frac (-20884402378669030413521905045311) (27744059401991211330662563840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2211125301000000 : Int) * (1590781245689 : Int) * (173400371262445070816641024 : Int) = (54959635323425704334203125 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G005082Y * q11EdgeS003G005082P03AtanValue.lo) = N3.frac (54959635323425704334203125) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (27744059401991211330662563840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-20884402378669030413521905045311 : Int) * 173400371262445070816641024 + (54959635323425704334203125 : Int) * 27744059401991211330662563840000) * (27744059401991211330662563840000 : Int) = (-12090860726920917720049405045311 : Int) * 27744059401991211330662563840000 * 173400371262445070816641024 := rfl
  have hBridge57 : ((q11EdgeS003G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P03AtanValue.lo)) = N3.frac (-12090860726920917720049405045311) (27744059401991211330662563840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((628657779319 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-470853848457 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P03LogValue.hi) - (1 : Rat)) = N3.frac (-470853848457) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (12616537515892201250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (22177160117680365591 : Int) * (-470853848457 : Int) * (13872029700995605665331281920000 : Int) = (-10442201189256895146349071243087 : Int) * 12616537515892201250 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P03LogValue.hi) - (1 : Rat))) = N3.frac (-10442201189256895146349071243087) (13872029700995605665331281920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10093230012713761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2211125301000000 : Int) * (1590781245691 : Int) * (173400371262445070816641024 : Int) = (54959635323494801999859375 : Int) * 10093230012713761 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G005082Y * q11EdgeS003G005082P03AtanValue.hi) = N3.frac (54959635323494801999859375) (173400371262445070816641024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (173400371262445070816641024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13872029700995605665331281920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-10442201189256895146349071243087 : Int) * 173400371262445070816641024 + (54959635323494801999859375 : Int) * 13872029700995605665331281920000) * (13872029700995605665331281920000 : Int) = (-6045430363377310986360321243087 : Int) * 13872029700995605665331281920000 * 173400371262445070816641024 := rfl
  have hBridge77 : ((q11EdgeS003G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P03AtanValue.hi)) = N3.frac (-6045430363377310986360321243087) (13872029700995605665331281920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (27744059401991211330662563840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-479167153100 : Int) * 27744059401991211330662563840000 ≤ (-12090860726920917720049405045311 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19688337738759439449559257841664 rfl
  have hInt80 : (-12090860726920917720049405045311 : Int) * 1099511627776 < ((-479167153100 : Int)+1) * 27744059401991211330662563840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8055721663231771881103305998335 rfl
  have hBridge81 : (rdn ((q11EdgeS003G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P03AtanValue.lo))) = N3.frac (-479167153100) 1099511627776 := root129_rdn_cert (-479167153100 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13872029700995605665331281920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-479167153092 : Int)-1) * 13872029700995605665331281920000 < (-6045430363377310986360321243087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4162014881247542677723821375487 rfl
  have hInt84 : (-6045430363377310986360321243087 : Int) * 1099511627776 ≤ (-479167153092 : Int) * 13872029700995605665331281920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9710014819748062987607460544512 rfl
  have hBridge85 : (rup ((q11EdgeS003G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P03AtanValue.hi))) = N3.frac (-479167153092) 1099511627776 := root129_rup_cert (-479167153092 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G005082P03.g.lo = N3.frac (-119791788275) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-479167153100 : Int) * 274877906944 = (-119791788275 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P03AtanValue.lo))) = q11EdgeS003G005082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G005082P03.g.hi = N3.frac (-119791788273) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-479167153092 : Int) * 274877906944 = (-119791788273 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G005082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G005082Y * q11EdgeS003G005082P03AtanValue.hi))) = q11EdgeS003G005082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G005082P03.l.lo = N3.frac (1257315558631) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1257315558631 : Int) * 2199023255552 = (1257315558631 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P03LogValue.lo) = q11EdgeS003G005082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G005082P03.l.hi = N3.frac (628657779319) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (628657779319 : Int) * 1099511627776 = (628657779319 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G005082P03LogValue.hi) = q11EdgeS003G005082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G005082P03.a.lo = N3.frac (1590781245689) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1590781245689 : Int) * 1099511627776 = (1590781245689 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G005082P03AtanValue.lo = q11EdgeS003G005082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G005082P03.a.hi = N3.frac (1590781245691) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1590781245691 : Int) * 1099511627776 = (1590781245691 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G005082P03AtanValue.hi = q11EdgeS003G005082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G005082P03_exact : edge (q11EdgeS003G005082X - pinnedEdge 3) q11EdgeS003G005082Y = q11EdgeS003G005082P03 := by
  rw [q11EdgeS003G005082P03U_exact]
  exact q11EdgeS003G005082P03AtU_exact

end Li2Lean.P0.Q11Data
end
