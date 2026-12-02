/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G007.Coordinates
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
def q11EdgeS000G007082F00U : Rat := ((14532057876426081186669 : Rat) / 5000165455763525405000)
def q11EdgeS000G007082F00LogArgument : Rat := ((211185044456644822187081380487721263223315561 : Rat) / 25001654585010863733774739594080414025000000)
def q11EdgeS000G007082F00AtanArgument : Rat := ((4844019292142027062223 : Rat) / 21955340650000000000)
theorem q11EdgeS000G007082F00U_exact : q11EdgeS000G007082X + frequencyEdge 0 = q11EdgeS000G007082F00U := by
  have hBridge1 : q11EdgeS000G007082X = N3.frac (12031975148544318484169) (5000165455763525405000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031975148544318484169 : Int) * 2 + (1 : Int) * 5000165455763525405000) * (5000165455763525405000 : Int) = (14532057876426081186669 : Int) * 5000165455763525405000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G007082X + frequencyEdge 0) = N3.frac (14532057876426081186669) (5000165455763525405000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G007082F00U = N3.frac (14532057876426081186669) (5000165455763525405000) := rfl
  have hInt9 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14532057876426081186669 : Int) * 5000165455763525405000 = (14532057876426081186669 : Int) * 5000165455763525405000 := rfl
  have hBridge12 : (q11EdgeS000G007082X + frequencyEdge 0) = q11EdgeS000G007082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G007082F00LogArgument_exact : q11EdgeS000G007082F00U ^ 2 + q11EdgeS000G007082Y ^ 2 = q11EdgeS000G007082F00LogArgument := by
  have hBridge1 : q11EdgeS000G007082F00U = N3.frac (14532057876426081186669) (5000165455763525405000) := rfl
  have hInt2 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14532057876426081186669 : Int) * (14532057876426081186669 : Int) * (25001654585010863733774739594080414025000000 : Int) = (211180706123797304305278880487721263223315561 : Int) * 5000165455763525405000 * 5000165455763525405000 := rfl
  have hBridge6 : (q11EdgeS000G007082F00U * q11EdgeS000G007082F00U) = N3.frac (211180706123797304305278880487721263223315561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00U ^ 2) = (q11EdgeS000G007082F00U * q11EdgeS000G007082F00U) := pow_two q11EdgeS000G007082F00U
  have hBridge8 : (q11EdgeS000G007082F00U ^ 2) = N3.frac (211180706123797304305278880487721263223315561) (25001654585010863733774739594080414025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt10 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13173204390000000 : Int) * (13173204390000000 : Int) * (1000066183400434549350989583763216561 : Int) = (173533313900715272100000000000000 : Int) * 1000033091152705081 * 1000033091152705081 := rfl
  have hBridge14 : (q11EdgeS000G007082Y * q11EdgeS000G007082Y) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G007082Y ^ 2) = (q11EdgeS000G007082Y * q11EdgeS000G007082Y) := pow_two q11EdgeS000G007082Y
  have hBridge16 : (q11EdgeS000G007082Y ^ 2) = N3.frac (173533313900715272100000000000000) (1000066183400434549350989583763216561) := hBridge15.trans hBridge14
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000066183400434549350989583763216561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((211180706123797304305278880487721263223315561 : Int) * 1000066183400434549350989583763216561 + (173533313900715272100000000000000 : Int) * 25001654585010863733774739594080414025000000) * (25001654585010863733774739594080414025000000 : Int) = (211185044456644822187081380487721263223315561 : Int) * 25001654585010863733774739594080414025000000 * 1000066183400434549350989583763216561 := rfl
  have hBridge21 : ((q11EdgeS000G007082F00U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = N3.frac (211185044456644822187081380487721263223315561) (25001654585010863733774739594080414025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G007082F00LogArgument = N3.frac (211185044456644822187081380487721263223315561) (25001654585010863733774739594080414025000000) := rfl
  have hInt23 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (211185044456644822187081380487721263223315561 : Int) * 25001654585010863733774739594080414025000000 = (211185044456644822187081380487721263223315561 : Int) * 25001654585010863733774739594080414025000000 := rfl
  have hBridge26 : ((q11EdgeS000G007082F00U ^ 2) + (q11EdgeS000G007082Y ^ 2)) = q11EdgeS000G007082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G007082F00AtanArgument_exact : q11EdgeS000G007082F00U / q11EdgeS000G007082Y = q11EdgeS000G007082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G007082F00U = N3.frac (14532057876426081186669) (5000165455763525405000) := rfl
  have hBridge2 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
  have hInt3 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (13173204390000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14532057876426081186669 : Int) * 1000033091152705081 * (21955340650000000000 : Int) = (4844019292142027062223 : Int) * 5000165455763525405000 * (13173204390000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G007082F00U / q11EdgeS000G007082Y) = N3.frac (4844019292142027062223) (21955340650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G007082F00AtanArgument = N3.frac (4844019292142027062223) (21955340650000000000) := rfl
  have hInt10 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4844019292142027062223 : Int) * 21955340650000000000 = (4844019292142027062223 : Int) * 21955340650000000000 := rfl
  have hBridge13 : (q11EdgeS000G007082F00U / q11EdgeS000G007082Y) = q11EdgeS000G007082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G007082F00LogK : Int := 3
def q11EdgeS000G007082F00LogDown : Rat := ((1160925225983 : Rat) / 1099511627776)
def q11EdgeS000G007082F00LogUp : Rat := ((1133716041 : Rat) / 1073741824)
def q11EdgeS000G007082F00LogY : Rat := ((61413598207 : Rat) / 2260436853759)
theorem q11EdgeS000G007082F00LogK_exact : logRed q11EdgeS000G007082F00LogArgument = q11EdgeS000G007082F00LogK := by
  have hBridge1 : q11EdgeS000G007082F00LogArgument = N3.frac (211185044456644822187081380487721263223315561) (25001654585010863733774739594080414025000000) := rfl
  have hInt2 : (25001654585010863733774739594080414025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11399860130939795184528135793715937464457959 : Int) * 211185044456644822187081380487721263223315561 + (96292825755436194073102744827908581372311427 : Int) * 25001654585010863733774739594080414025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G007082F00LogArgument.num = (211185044456644822187081380487721263223315561 : Int) ∧ q11EdgeS000G007082F00LogArgument.den = (25001654585010863733774739594080414025000000 : Nat) := N3.canonical hInt2 (-11399860130939795184528135793715937464457959) (96292825755436194073102744827908581372311427) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 147 ≤ 211185044456644822187081380487721263223315561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (211185044456644822187081380487721263223315561 : Nat) < 2 ^ (147 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 211185044456644822187081380487721263223315561 = 147 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25001654585010863733774739594080414025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25001654585010863733774739594080414025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25001654585010863733774739594080414025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (200013236680086909870197916752643312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (211185044456644822187081380487721263223315561 : Int) * 1 * (200013236680086909870197916752643312200000000 : Int) = (211185044456644822187081380487721263223315561 : Int) * 25001654585010863733774739594080414025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G007082F00LogArgument / pow2z (3 : Int)) = N3.frac (211185044456644822187081380487721263223315561) (200013236680086909870197916752643312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (200013236680086909870197916752643312200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200013236680086909870197916752643312199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (211185044456644822187081380487721263223315561 : Int) * 3 ≤ (4 : Int) * 200013236680086909870197916752643312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166497813350413172919547525547409459130053317 rfl
  have hBridge42 : (q11EdgeS000G007082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (200013236680086909870197916752643312200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200013236680086909870197916752643312199999999 rfl
  have hInt45 : (2 : Int) * 200013236680086909870197916752643312200000000 ≤ (211185044456644822187081380487721263223315561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233528660009760646820848307957877165269946683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G007082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (147 : Int) - 144 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G007082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G007082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 211185044456644822187081380487721263223315561 : Int) - (Nat.log2 25001654585010863733774739594080414025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G007082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G007082F00LogDown_exact : rdn (q11EdgeS000G007082F00LogArgument / pow2z q11EdgeS000G007082F00LogK) = q11EdgeS000G007082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G007082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G007082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F00LogArgument = N3.frac (211185044456644822187081380487721263223315561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200013236680086909870197916752643312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211185044456644822187081380487721263223315561 : Int) * 1 * (200013236680086909870197916752643312200000000 : Int) = (211185044456644822187081380487721263223315561 : Int) * 25001654585010863733774739594080414025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F00LogArgument / pow2z q11EdgeS000G007082F00LogK) = N3.frac (211185044456644822187081380487721263223315561) (200013236680086909870197916752643312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200013236680086909870197916752643312200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1160925225983 : Int) * 200013236680086909870197916752643312200000000 ≤ (211185044456644822187081380487721263223315561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51313385260259355637352179256036178220622336 rfl
  have hInt18 : (211185044456644822187081380487721263223315561 : Int) * 1099511627776 < ((1160925225983 : Int)+1) * 200013236680086909870197916752643312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148699851419827554232845737496607133979377663 rfl
  have hBridge19 : (rdn (q11EdgeS000G007082F00LogArgument / pow2z q11EdgeS000G007082F00LogK)) = N3.frac (1160925225983) 1099511627776 := root129_rdn_cert (1160925225983 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082F00LogDown = N3.frac (1160925225983) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160925225983 : Int) * 1099511627776 = (1160925225983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G007082F00LogArgument / pow2z q11EdgeS000G007082F00LogK)) = q11EdgeS000G007082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082F00LogUp_exact : rup (q11EdgeS000G007082F00LogArgument / pow2z q11EdgeS000G007082F00LogK) = q11EdgeS000G007082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G007082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G007082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G007082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F00LogArgument = N3.frac (211185044456644822187081380487721263223315561) (25001654585010863733774739594080414025000000) := rfl
  have hInt10 : (25001654585010863733774739594080414025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (200013236680086909870197916752643312200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (211185044456644822187081380487721263223315561 : Int) * 1 * (200013236680086909870197916752643312200000000 : Int) = (211185044456644822187081380487721263223315561 : Int) * 25001654585010863733774739594080414025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F00LogArgument / pow2z q11EdgeS000G007082F00LogK) = N3.frac (211185044456644822187081380487721263223315561) (200013236680086909870197916752643312200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (200013236680086909870197916752643312200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1160925225984 : Int)-1) * 200013236680086909870197916752643312200000000 < (211185044456644822187081380487721263223315561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51313385260259355637352179256036178220622335 rfl
  have hInt18 : (211185044456644822187081380487721263223315561 : Int) * 1099511627776 ≤ (1160925225984 : Int) * 200013236680086909870197916752643312200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148699851419827554232845737496607133979377664 rfl
  have hBridge19 : (rup (q11EdgeS000G007082F00LogArgument / pow2z q11EdgeS000G007082F00LogK)) = N3.frac (1160925225984) 1099511627776 := root129_rup_cert (1160925225984 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G007082F00LogUp = N3.frac (1133716041) (1073741824) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1160925225984 : Int) * 1073741824 = (1133716041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G007082F00LogArgument / pow2z q11EdgeS000G007082F00LogK)) = q11EdgeS000G007082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G007082F00LogY_exact : logCoordinate q11EdgeS000G007082F00LogDown = q11EdgeS000G007082F00LogY := by
  have hBridge1 : q11EdgeS000G007082F00LogDown = N3.frac (1160925225983) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1160925225983 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (61413598207 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G007082F00LogDown - (1 : Rat)) = N3.frac (61413598207) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1160925225983 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2260436853759 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G007082F00LogDown + (1 : Rat)) = N3.frac (2260436853759) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61413598207 : Int) * 1099511627776 * (2260436853759 : Int) = (61413598207 : Int) * 1099511627776 * (2260436853759 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G007082F00LogDown - (1 : Rat)) / (q11EdgeS000G007082F00LogDown + (1 : Rat))) = N3.frac (61413598207) (2260436853759) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G007082F00LogDown = ((q11EdgeS000G007082F00LogDown - (1 : Rat)) / (q11EdgeS000G007082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G007082F00LogDown = N3.frac (61413598207) (2260436853759) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hInt23 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61413598207 : Int) * 2260436853759 = (61413598207 : Int) * 2260436853759 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G007082F00LogDown = q11EdgeS000G007082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G007082F00LogH0 : Rat := ((63866353501310360085114652051702320392963503691501859587694982748139929026843713424441752609283452515950893358916059896275932 : Rat) / 63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685)
def q11EdgeS000G007082F00LogH1 : Rat := ((4167269794869010356928039689783590726838174079202126021625696670026079214021886166581928852468054303 : Rat) / 12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885)
def q11EdgeS000G007082F00LogH2 : Rat := ((489389626253376694721008425250415960074968346357334419645562440452525460192 : Rat) / 2445657918254576804754993903320884033860944733958966209820427870377637393085)
def q11EdgeS000G007082F00LogH3 : Rat := ((13683346425868725652319077844902556231340580913435 : Rat) / 95728432537842787772672800056844564547382243444057)
def q11EdgeS000G007082F00LogH4 : Rat := ((2082935819946419695528316 : Rat) / 18735107489383584758910297)
def q11EdgeS000G007082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082F00LogP1 : Rat := ((3771630044730833614849 : Rat) / 5109574769831886752430081)
def q11EdgeS000G007082F00LogP2 : Rat := ((14225193194316309974393343619305256473292801 : Rat) / 26107754328502578483456218197321244876558793666561)
def q11EdgeS000G007082F00LogP3 : Rat := ((53652166043783974102766387567892085664897261350876878980838402049 : Rat) / 133399522813886007532090576544775492756051530943216338717477883838780221441)
def q11EdgeS000G007082F00LogP4 : Rat := ((202356121415623062625969063864389640480764133457902101690343863898460796530187478425601 : Rat) / 681614836077445122737480099211285330052912889060265801140377949506748231801594197944660686049566721)
def q11EdgeS000G007082F00LogP5 : Rat := ((763212427266364409680401401888035991125265031905033529850829760912790104840164219997867341565902178135349249 : Rat) / 3482761969164410881514164359496947666727773226409084755394214275730911844936632805331812991736786689109765832056863896934401)
def q11EdgeS000G007082F00LogP6 : Rat := ((2878554921189766095319682958257482593612527518754734942453091336087448285191077988196516989640198545327693206967816978035767398401 : Rat) / 17795432686972493396948998400081123357774220339498536425508775489299129170365979136544409743031012921327536347995548966592410983072038686612996116481)
theorem q11EdgeS000G007082F00LogH6_exact : hsum (q11EdgeS000G007082F00LogY ^ 2) 6 0 = q11EdgeS000G007082F00LogH6 := by
  have hBridge1 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hInt2 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61413598207 : Int) * (61413598207 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 2260436853759 * 2260436853759 := rfl
  have hBridge6 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00LogY ^ 2) = (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) := pow_two q11EdgeS000G007082F00LogY
  have hBridge8 : (q11EdgeS000G007082F00LogY ^ 2) = N3.frac (3771630044730833614849) (5109574769831886752430081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G007082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G007082F00LogH5_exact : hsum (q11EdgeS000G007082F00LogY ^ 2) 5 1 = q11EdgeS000G007082F00LogH5 := by
  have hBridge1 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hInt2 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61413598207 : Int) * (61413598207 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 2260436853759 * 2260436853759 := rfl
  have hBridge6 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00LogY ^ 2) = (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) := pow_two q11EdgeS000G007082F00LogY
  have hBridge8 : (q11EdgeS000G007082F00LogY ^ 2) = N3.frac (3771630044730833614849) (5109574769831886752430081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3771630044730833614849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5109574769831886752430081 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH6)) = q11EdgeS000G007082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F00LogY ^ 2) 5 0 q11EdgeS000G007082F00LogH6 q11EdgeS000G007082F00LogH5 q11EdgeS000G007082F00LogH6_exact hBridge32
theorem q11EdgeS000G007082F00LogH4_exact : hsum (q11EdgeS000G007082F00LogY ^ 2) 4 2 = q11EdgeS000G007082F00LogH4 := by
  have hBridge1 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hInt2 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61413598207 : Int) * (61413598207 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 2260436853759 * 2260436853759 := rfl
  have hBridge6 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00LogY ^ 2) = (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) := pow_two q11EdgeS000G007082F00LogY
  have hBridge8 : (q11EdgeS000G007082F00LogY ^ 2) = N3.frac (3771630044730833614849) (5109574769831886752430081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F00LogH4 = N3.frac (2082935819946419695528316) (18735107489383584758910297) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56205322468150754276730891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3771630044730833614849 : Int) * (1 : Int) * (56205322468150754276730891 : Int) = (3771630044730833614849 : Int) * 5109574769831886752430081 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH5) = N3.frac (3771630044730833614849) (56205322468150754276730891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56205322468150754276730891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18735107489383584758910297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56205322468150754276730891 + (3771630044730833614849 : Int) * 9) * (18735107489383584758910297 : Int) = (2082935819946419695528316 : Int) * 9 * 56205322468150754276730891 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH5)) = N3.frac (2082935819946419695528316) (18735107489383584758910297) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18735107489383584758910297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18735107489383584758910297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2082935819946419695528316 : Int) * 18735107489383584758910297 = (2082935819946419695528316 : Int) * 18735107489383584758910297 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH5)) = q11EdgeS000G007082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F00LogY ^ 2) 4 1 q11EdgeS000G007082F00LogH5 q11EdgeS000G007082F00LogH4 q11EdgeS000G007082F00LogH5_exact hBridge32
theorem q11EdgeS000G007082F00LogH3_exact : hsum (q11EdgeS000G007082F00LogY ^ 2) 3 3 = q11EdgeS000G007082F00LogH3 := by
  have hBridge1 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hInt2 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61413598207 : Int) * (61413598207 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 2260436853759 * 2260436853759 := rfl
  have hBridge6 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00LogY ^ 2) = (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) := pow_two q11EdgeS000G007082F00LogY
  have hBridge8 : (q11EdgeS000G007082F00LogY ^ 2) = N3.frac (3771630044730833614849) (5109574769831886752430081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F00LogH3 = N3.frac (13683346425868725652319077844902556231340580913435) (95728432537842787772672800056844564547382243444057) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F00LogH4 = N3.frac (2082935819946419695528316) (18735107489383584758910297) := rfl
  have hInt19 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18735107489383584758910297 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (95728432537842787772672800056844564547382243444057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3771630044730833614849 : Int) * (2082935819946419695528316 : Int) * (95728432537842787772672800056844564547382243444057 : Int) = (7856063319755970508677836781904153143117564284 : Int) * 5109574769831886752430081 * 18735107489383584758910297 := rfl
  have hBridge23 : ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH4) = N3.frac (7856063319755970508677836781904153143117564284) (95728432537842787772672800056844564547382243444057) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95728432537842787772672800056844564547382243444057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95728432537842787772672800056844564547382243444057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 95728432537842787772672800056844564547382243444057 + (7856063319755970508677836781904153143117564284 : Int) * 7) * (95728432537842787772672800056844564547382243444057 : Int) = (13683346425868725652319077844902556231340580913435 : Int) * 7 * 95728432537842787772672800056844564547382243444057 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH4)) = N3.frac (13683346425868725652319077844902556231340580913435) (95728432537842787772672800056844564547382243444057) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95728432537842787772672800056844564547382243444057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95728432537842787772672800056844564547382243444057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13683346425868725652319077844902556231340580913435 : Int) * 95728432537842787772672800056844564547382243444057 = (13683346425868725652319077844902556231340580913435 : Int) * 95728432537842787772672800056844564547382243444057 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH4)) = q11EdgeS000G007082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F00LogY ^ 2) 3 2 q11EdgeS000G007082F00LogH4 q11EdgeS000G007082F00LogH3 q11EdgeS000G007082F00LogH4_exact hBridge32
theorem q11EdgeS000G007082F00LogH2_exact : hsum (q11EdgeS000G007082F00LogY ^ 2) 2 4 = q11EdgeS000G007082F00LogH2 := by
  have hBridge1 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hInt2 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61413598207 : Int) * (61413598207 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 2260436853759 * 2260436853759 := rfl
  have hBridge6 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00LogY ^ 2) = (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) := pow_two q11EdgeS000G007082F00LogY
  have hBridge8 : (q11EdgeS000G007082F00LogY ^ 2) = N3.frac (3771630044730833614849) (5109574769831886752430081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F00LogH2 = N3.frac (489389626253376694721008425250415960074968346357334419645562440452525460192) (2445657918254576804754993903320884033860944733958966209820427870377637393085) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F00LogH3 = N3.frac (13683346425868725652319077844902556231340580913435) (95728432537842787772672800056844564547382243444057) := rfl
  have hInt19 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95728432537842787772672800056844564547382243444057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (489131583650915360950998780664176806772188946791793241964085574075527478617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3771630044730833614849 : Int) * (13683346425868725652319077844902556231340580913435 : Int) * (489131583650915360950998780664176806772188946791793241964085574075527478617 : Int) = (51608520492266754001928917247830660555879913108235536295373275399596315 : Int) * 5109574769831886752430081 * 95728432537842787772672800056844564547382243444057 := rfl
  have hBridge23 : ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH3) = N3.frac (51608520492266754001928917247830660555879913108235536295373275399596315) (489131583650915360950998780664176806772188946791793241964085574075527478617) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (489131583650915360950998780664176806772188946791793241964085574075527478617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2445657918254576804754993903320884033860944733958966209820427870377637393085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 489131583650915360950998780664176806772188946791793241964085574075527478617 + (51608520492266754001928917247830660555879913108235536295373275399596315 : Int) * 5) * (2445657918254576804754993903320884033860944733958966209820427870377637393085 : Int) = (489389626253376694721008425250415960074968346357334419645562440452525460192 : Int) * 5 * 489131583650915360950998780664176806772188946791793241964085574075527478617 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH3)) = N3.frac (489389626253376694721008425250415960074968346357334419645562440452525460192) (2445657918254576804754993903320884033860944733958966209820427870377637393085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2445657918254576804754993903320884033860944733958966209820427870377637393085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2445657918254576804754993903320884033860944733958966209820427870377637393085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (489389626253376694721008425250415960074968346357334419645562440452525460192 : Int) * 2445657918254576804754993903320884033860944733958966209820427870377637393085 = (489389626253376694721008425250415960074968346357334419645562440452525460192 : Int) * 2445657918254576804754993903320884033860944733958966209820427870377637393085 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH3)) = q11EdgeS000G007082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F00LogY ^ 2) 2 3 q11EdgeS000G007082F00LogH3 q11EdgeS000G007082F00LogH2 q11EdgeS000G007082F00LogH3_exact hBridge32
theorem q11EdgeS000G007082F00LogH1_exact : hsum (q11EdgeS000G007082F00LogY ^ 2) 1 5 = q11EdgeS000G007082F00LogH1 := by
  have hBridge1 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hInt2 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61413598207 : Int) * (61413598207 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 2260436853759 * 2260436853759 := rfl
  have hBridge6 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00LogY ^ 2) = (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) := pow_two q11EdgeS000G007082F00LogY
  have hBridge8 : (q11EdgeS000G007082F00LogY ^ 2) = N3.frac (3771630044730833614849) (5109574769831886752430081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F00LogH1 = N3.frac (4167269794869010356928039689783590726838174079202126021625696670026079214021886166581928852468054303) (12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F00LogH2 = N3.frac (489389626253376694721008425250415960074968346357334419645562440452525460192) (2445657918254576804754993903320884033860944733958966209820427870377637393085) := rfl
  have hInt19 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2445657918254576804754993903320884033860944733958966209820427870377637393085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3771630044730833614849 : Int) * (489389626253376694721008425250415960074968346357334419645562440452525460192 : Int) * (12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885 : Int) = (1845796617956829087883527936847043181484201611612792434498089707062241901032734697891326609591008 : Int) * 5109574769831886752430081 * 2445657918254576804754993903320884033860944733958966209820427870377637393085 := rfl
  have hBridge23 : ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH2) = N3.frac (1845796617956829087883527936847043181484201611612792434498089707062241901032734697891326609591008) (12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885 + (1845796617956829087883527936847043181484201611612792434498089707062241901032734697891326609591008 : Int) * 3) * (12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885 : Int) = (4167269794869010356928039689783590726838174079202126021625696670026079214021886166581928852468054303 : Int) * 3 * 12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH2)) = N3.frac (4167269794869010356928039689783590726838174079202126021625696670026079214021886166581928852468054303) (12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4167269794869010356928039689783590726838174079202126021625696670026079214021886166581928852468054303 : Int) * 12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885 = (4167269794869010356928039689783590726838174079202126021625696670026079214021886166581928852468054303 : Int) * 12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH2)) = q11EdgeS000G007082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F00LogY ^ 2) 1 4 q11EdgeS000G007082F00LogH2 q11EdgeS000G007082F00LogH1 q11EdgeS000G007082F00LogH2_exact hBridge32
theorem q11EdgeS000G007082F00LogH0_exact : hsum (q11EdgeS000G007082F00LogY ^ 2) 0 6 = q11EdgeS000G007082F00LogH0 := by
  have hBridge1 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hInt2 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61413598207 : Int) * (61413598207 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 2260436853759 * 2260436853759 := rfl
  have hBridge6 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00LogY ^ 2) = (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) := pow_two q11EdgeS000G007082F00LogY
  have hBridge8 : (q11EdgeS000G007082F00LogY ^ 2) = N3.frac (3771630044730833614849) (5109574769831886752430081) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G007082F00LogH0 = N3.frac (63866353501310360085114652051702320392963503691501859587694982748139929026843713424441752609283452515950893358916059896275932) (63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G007082F00LogH1 = N3.frac (4167269794869010356928039689783590726838174079202126021625696670026079214021886166581928852468054303) (12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885) := rfl
  have hInt19 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3771630044730833614849 : Int) * (4167269794869010356928039689783590726838174079202126021625696670026079214021886166581928852468054303 : Int) * (63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685 : Int) = (15717399962827257354972127591613169620994540668639072134387693073211869672111993358514427442363215605186437873555119145247 : Int) * 5109574769831886752430081 * 12496271994753160583520468485540231050970069632771539687573595740957050916362560295652112577575389885 := rfl
  have hBridge23 : ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH1) = N3.frac (15717399962827257354972127591613169620994540668639072134387693073211869672111993358514427442363215605186437873555119145247) (63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685 + (15717399962827257354972127591613169620994540668639072134387693073211869672111993358514427442363215605186437873555119145247 : Int) * 1) * (63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685 : Int) = (63866353501310360085114652051702320392963503691501859587694982748139929026843713424441752609283452515950893358916059896275932 : Int) * 1 * 63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH1)) = N3.frac (63866353501310360085114652051702320392963503691501859587694982748139929026843713424441752609283452515950893358916059896275932) (63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63866353501310360085114652051702320392963503691501859587694982748139929026843713424441752609283452515950893358916059896275932 : Int) * 63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685 = (63866353501310360085114652051702320392963503691501859587694982748139929026843713424441752609283452515950893358916059896275932 : Int) * 63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G007082F00LogY ^ 2) * q11EdgeS000G007082F00LogH1)) = q11EdgeS000G007082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G007082F00LogY ^ 2) 0 5 q11EdgeS000G007082F00LogH1 q11EdgeS000G007082F00LogH0 q11EdgeS000G007082F00LogH1_exact hBridge32
theorem q11EdgeS000G007082F00LogP0_exact : (q11EdgeS000G007082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G007082F00LogP0 := by
  have hBridge1 : q11EdgeS000G007082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G007082F00LogP1_exact : (q11EdgeS000G007082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G007082F00LogP1 := by
  have hBridge1 : q11EdgeS000G007082F00LogP1 = N3.frac (3771630044730833614849) (5109574769831886752430081) := rfl
  have hBridge2 : q11EdgeS000G007082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hInt4 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61413598207 : Int) * (61413598207 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 2260436853759 * 2260436853759 := rfl
  have hBridge8 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F00LogY ^ 2) = (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) := pow_two q11EdgeS000G007082F00LogY
  have hBridge10 : (q11EdgeS000G007082F00LogY ^ 2) = N3.frac (3771630044730833614849) (5109574769831886752430081) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3771630044730833614849 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 1 * 5109574769831886752430081 := rfl
  have hBridge15 : (q11EdgeS000G007082F00LogP0 * (q11EdgeS000G007082F00LogY ^ 2)) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3771630044730833614849 : Int) * 5109574769831886752430081 = (3771630044730833614849 : Int) * 5109574769831886752430081 := rfl
  have hBridge19 : (q11EdgeS000G007082F00LogP0 * (q11EdgeS000G007082F00LogY ^ 2)) = q11EdgeS000G007082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F00LogY ^ 2) 0 q11EdgeS000G007082F00LogP0 q11EdgeS000G007082F00LogP1 q11EdgeS000G007082F00LogP0_exact hBridge19
theorem q11EdgeS000G007082F00LogP2_exact : (q11EdgeS000G007082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G007082F00LogP2 := by
  have hBridge1 : q11EdgeS000G007082F00LogP2 = N3.frac (14225193194316309974393343619305256473292801) (26107754328502578483456218197321244876558793666561) := rfl
  have hBridge2 : q11EdgeS000G007082F00LogP1 = N3.frac (3771630044730833614849) (5109574769831886752430081) := rfl
  have hBridge3 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hInt4 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61413598207 : Int) * (61413598207 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 2260436853759 * 2260436853759 := rfl
  have hBridge8 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F00LogY ^ 2) = (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) := pow_two q11EdgeS000G007082F00LogY
  have hBridge10 : (q11EdgeS000G007082F00LogY ^ 2) = N3.frac (3771630044730833614849) (5109574769831886752430081) := hBridge9.trans hBridge8
  have hInt11 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26107754328502578483456218197321244876558793666561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3771630044730833614849 : Int) * (3771630044730833614849 : Int) * (26107754328502578483456218197321244876558793666561 : Int) = (14225193194316309974393343619305256473292801 : Int) * 5109574769831886752430081 * 5109574769831886752430081 := rfl
  have hBridge15 : (q11EdgeS000G007082F00LogP1 * (q11EdgeS000G007082F00LogY ^ 2)) = N3.frac (14225193194316309974393343619305256473292801) (26107754328502578483456218197321244876558793666561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26107754328502578483456218197321244876558793666561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26107754328502578483456218197321244876558793666561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14225193194316309974393343619305256473292801 : Int) * 26107754328502578483456218197321244876558793666561 = (14225193194316309974393343619305256473292801 : Int) * 26107754328502578483456218197321244876558793666561 := rfl
  have hBridge19 : (q11EdgeS000G007082F00LogP1 * (q11EdgeS000G007082F00LogY ^ 2)) = q11EdgeS000G007082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F00LogY ^ 2) 1 q11EdgeS000G007082F00LogP1 q11EdgeS000G007082F00LogP2 q11EdgeS000G007082F00LogP1_exact hBridge19
theorem q11EdgeS000G007082F00LogP3_exact : (q11EdgeS000G007082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G007082F00LogP3 := by
  have hBridge1 : q11EdgeS000G007082F00LogP3 = N3.frac (53652166043783974102766387567892085664897261350876878980838402049) (133399522813886007532090576544775492756051530943216338717477883838780221441) := rfl
  have hBridge2 : q11EdgeS000G007082F00LogP2 = N3.frac (14225193194316309974393343619305256473292801) (26107754328502578483456218197321244876558793666561) := rfl
  have hBridge3 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hInt4 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61413598207 : Int) * (61413598207 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 2260436853759 * 2260436853759 := rfl
  have hBridge8 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F00LogY ^ 2) = (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) := pow_two q11EdgeS000G007082F00LogY
  have hBridge10 : (q11EdgeS000G007082F00LogY ^ 2) = N3.frac (3771630044730833614849) (5109574769831886752430081) := hBridge9.trans hBridge8
  have hInt11 : (26107754328502578483456218197321244876558793666561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (133399522813886007532090576544775492756051530943216338717477883838780221441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14225193194316309974393343619305256473292801 : Int) * (3771630044730833614849 : Int) * (133399522813886007532090576544775492756051530943216338717477883838780221441 : Int) = (53652166043783974102766387567892085664897261350876878980838402049 : Int) * 26107754328502578483456218197321244876558793666561 * 5109574769831886752430081 := rfl
  have hBridge15 : (q11EdgeS000G007082F00LogP2 * (q11EdgeS000G007082F00LogY ^ 2)) = N3.frac (53652166043783974102766387567892085664897261350876878980838402049) (133399522813886007532090576544775492756051530943216338717477883838780221441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (133399522813886007532090576544775492756051530943216338717477883838780221441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (133399522813886007532090576544775492756051530943216338717477883838780221441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (53652166043783974102766387567892085664897261350876878980838402049 : Int) * 133399522813886007532090576544775492756051530943216338717477883838780221441 = (53652166043783974102766387567892085664897261350876878980838402049 : Int) * 133399522813886007532090576544775492756051530943216338717477883838780221441 := rfl
  have hBridge19 : (q11EdgeS000G007082F00LogP2 * (q11EdgeS000G007082F00LogY ^ 2)) = q11EdgeS000G007082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F00LogY ^ 2) 2 q11EdgeS000G007082F00LogP2 q11EdgeS000G007082F00LogP3 q11EdgeS000G007082F00LogP2_exact hBridge19
theorem q11EdgeS000G007082F00LogP4_exact : (q11EdgeS000G007082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G007082F00LogP4 := by
  have hBridge1 : q11EdgeS000G007082F00LogP4 = N3.frac (202356121415623062625969063864389640480764133457902101690343863898460796530187478425601) (681614836077445122737480099211285330052912889060265801140377949506748231801594197944660686049566721) := rfl
  have hBridge2 : q11EdgeS000G007082F00LogP3 = N3.frac (53652166043783974102766387567892085664897261350876878980838402049) (133399522813886007532090576544775492756051530943216338717477883838780221441) := rfl
  have hBridge3 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hInt4 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61413598207 : Int) * (61413598207 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 2260436853759 * 2260436853759 := rfl
  have hBridge8 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F00LogY ^ 2) = (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) := pow_two q11EdgeS000G007082F00LogY
  have hBridge10 : (q11EdgeS000G007082F00LogY ^ 2) = N3.frac (3771630044730833614849) (5109574769831886752430081) := hBridge9.trans hBridge8
  have hInt11 : (133399522813886007532090576544775492756051530943216338717477883838780221441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (681614836077445122737480099211285330052912889060265801140377949506748231801594197944660686049566721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53652166043783974102766387567892085664897261350876878980838402049 : Int) * (3771630044730833614849 : Int) * (681614836077445122737480099211285330052912889060265801140377949506748231801594197944660686049566721 : Int) = (202356121415623062625969063864389640480764133457902101690343863898460796530187478425601 : Int) * 133399522813886007532090576544775492756051530943216338717477883838780221441 * 5109574769831886752430081 := rfl
  have hBridge15 : (q11EdgeS000G007082F00LogP3 * (q11EdgeS000G007082F00LogY ^ 2)) = N3.frac (202356121415623062625969063864389640480764133457902101690343863898460796530187478425601) (681614836077445122737480099211285330052912889060265801140377949506748231801594197944660686049566721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (681614836077445122737480099211285330052912889060265801140377949506748231801594197944660686049566721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (681614836077445122737480099211285330052912889060265801140377949506748231801594197944660686049566721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (202356121415623062625969063864389640480764133457902101690343863898460796530187478425601 : Int) * 681614836077445122737480099211285330052912889060265801140377949506748231801594197944660686049566721 = (202356121415623062625969063864389640480764133457902101690343863898460796530187478425601 : Int) * 681614836077445122737480099211285330052912889060265801140377949506748231801594197944660686049566721 := rfl
  have hBridge19 : (q11EdgeS000G007082F00LogP3 * (q11EdgeS000G007082F00LogY ^ 2)) = q11EdgeS000G007082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F00LogY ^ 2) 3 q11EdgeS000G007082F00LogP3 q11EdgeS000G007082F00LogP4 q11EdgeS000G007082F00LogP3_exact hBridge19
theorem q11EdgeS000G007082F00LogP5_exact : (q11EdgeS000G007082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G007082F00LogP5 := by
  have hBridge1 : q11EdgeS000G007082F00LogP5 = N3.frac (763212427266364409680401401888035991125265031905033529850829760912790104840164219997867341565902178135349249) (3482761969164410881514164359496947666727773226409084755394214275730911844936632805331812991736786689109765832056863896934401) := rfl
  have hBridge2 : q11EdgeS000G007082F00LogP4 = N3.frac (202356121415623062625969063864389640480764133457902101690343863898460796530187478425601) (681614836077445122737480099211285330052912889060265801140377949506748231801594197944660686049566721) := rfl
  have hBridge3 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hInt4 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61413598207 : Int) * (61413598207 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 2260436853759 * 2260436853759 := rfl
  have hBridge8 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F00LogY ^ 2) = (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) := pow_two q11EdgeS000G007082F00LogY
  have hBridge10 : (q11EdgeS000G007082F00LogY ^ 2) = N3.frac (3771630044730833614849) (5109574769831886752430081) := hBridge9.trans hBridge8
  have hInt11 : (681614836077445122737480099211285330052912889060265801140377949506748231801594197944660686049566721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3482761969164410881514164359496947666727773226409084755394214275730911844936632805331812991736786689109765832056863896934401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (202356121415623062625969063864389640480764133457902101690343863898460796530187478425601 : Int) * (3771630044730833614849 : Int) * (3482761969164410881514164359496947666727773226409084755394214275730911844936632805331812991736786689109765832056863896934401 : Int) = (763212427266364409680401401888035991125265031905033529850829760912790104840164219997867341565902178135349249 : Int) * 681614836077445122737480099211285330052912889060265801140377949506748231801594197944660686049566721 * 5109574769831886752430081 := rfl
  have hBridge15 : (q11EdgeS000G007082F00LogP4 * (q11EdgeS000G007082F00LogY ^ 2)) = N3.frac (763212427266364409680401401888035991125265031905033529850829760912790104840164219997867341565902178135349249) (3482761969164410881514164359496947666727773226409084755394214275730911844936632805331812991736786689109765832056863896934401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3482761969164410881514164359496947666727773226409084755394214275730911844936632805331812991736786689109765832056863896934401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3482761969164410881514164359496947666727773226409084755394214275730911844936632805331812991736786689109765832056863896934401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (763212427266364409680401401888035991125265031905033529850829760912790104840164219997867341565902178135349249 : Int) * 3482761969164410881514164359496947666727773226409084755394214275730911844936632805331812991736786689109765832056863896934401 = (763212427266364409680401401888035991125265031905033529850829760912790104840164219997867341565902178135349249 : Int) * 3482761969164410881514164359496947666727773226409084755394214275730911844936632805331812991736786689109765832056863896934401 := rfl
  have hBridge19 : (q11EdgeS000G007082F00LogP4 * (q11EdgeS000G007082F00LogY ^ 2)) = q11EdgeS000G007082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F00LogY ^ 2) 4 q11EdgeS000G007082F00LogP4 q11EdgeS000G007082F00LogP5 q11EdgeS000G007082F00LogP4_exact hBridge19
theorem q11EdgeS000G007082F00LogP6_exact : (q11EdgeS000G007082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G007082F00LogP6 := by
  have hBridge1 : q11EdgeS000G007082F00LogP6 = N3.frac (2878554921189766095319682958257482593612527518754734942453091336087448285191077988196516989640198545327693206967816978035767398401) (17795432686972493396948998400081123357774220339498536425508775489299129170365979136544409743031012921327536347995548966592410983072038686612996116481) := rfl
  have hBridge2 : q11EdgeS000G007082F00LogP5 = N3.frac (763212427266364409680401401888035991125265031905033529850829760912790104840164219997867341565902178135349249) (3482761969164410881514164359496947666727773226409084755394214275730911844936632805331812991736786689109765832056863896934401) := rfl
  have hBridge3 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hInt4 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61413598207 : Int) * (61413598207 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 2260436853759 * 2260436853759 := rfl
  have hBridge8 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F00LogY ^ 2) = (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) := pow_two q11EdgeS000G007082F00LogY
  have hBridge10 : (q11EdgeS000G007082F00LogY ^ 2) = N3.frac (3771630044730833614849) (5109574769831886752430081) := hBridge9.trans hBridge8
  have hInt11 : (3482761969164410881514164359496947666727773226409084755394214275730911844936632805331812991736786689109765832056863896934401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17795432686972493396948998400081123357774220339498536425508775489299129170365979136544409743031012921327536347995548966592410983072038686612996116481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (763212427266364409680401401888035991125265031905033529850829760912790104840164219997867341565902178135349249 : Int) * (3771630044730833614849 : Int) * (17795432686972493396948998400081123357774220339498536425508775489299129170365979136544409743031012921327536347995548966592410983072038686612996116481 : Int) = (2878554921189766095319682958257482593612527518754734942453091336087448285191077988196516989640198545327693206967816978035767398401 : Int) * 3482761969164410881514164359496947666727773226409084755394214275730911844936632805331812991736786689109765832056863896934401 * 5109574769831886752430081 := rfl
  have hBridge15 : (q11EdgeS000G007082F00LogP5 * (q11EdgeS000G007082F00LogY ^ 2)) = N3.frac (2878554921189766095319682958257482593612527518754734942453091336087448285191077988196516989640198545327693206967816978035767398401) (17795432686972493396948998400081123357774220339498536425508775489299129170365979136544409743031012921327536347995548966592410983072038686612996116481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17795432686972493396948998400081123357774220339498536425508775489299129170365979136544409743031012921327536347995548966592410983072038686612996116481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17795432686972493396948998400081123357774220339498536425508775489299129170365979136544409743031012921327536347995548966592410983072038686612996116481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2878554921189766095319682958257482593612527518754734942453091336087448285191077988196516989640198545327693206967816978035767398401 : Int) * 17795432686972493396948998400081123357774220339498536425508775489299129170365979136544409743031012921327536347995548966592410983072038686612996116481 = (2878554921189766095319682958257482593612527518754734942453091336087448285191077988196516989640198545327693206967816978035767398401 : Int) * 17795432686972493396948998400081123357774220339498536425508775489299129170365979136544409743031012921327536347995548966592410983072038686612996116481 := rfl
  have hBridge19 : (q11EdgeS000G007082F00LogP5 * (q11EdgeS000G007082F00LogY ^ 2)) = q11EdgeS000G007082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F00LogY ^ 2) 5 q11EdgeS000G007082F00LogP5 q11EdgeS000G007082F00LogP6 q11EdgeS000G007082F00LogP5_exact hBridge19
def q11EdgeS000G007082F00LogPositive : QI := ⟨((2346129919013 : Rat) / 1099511627776), ((2346129919015 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082F00LogPositive_exact : logPos q11EdgeS000G007082F00LogArgument q11EdgeS000G007082F00LogK = q11EdgeS000G007082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G007082F00LogArgument q11EdgeS000G007082F00LogK q11EdgeS000G007082F00LogDown q11EdgeS000G007082F00LogUp q11EdgeS000G007082F00LogY q11EdgeS000G007082F00LogH0 q11EdgeS000G007082F00LogP6 q11EdgeS000G007082F00LogPositive
    q11EdgeS000G007082F00LogDown_exact q11EdgeS000G007082F00LogUp_exact q11EdgeS000G007082F00LogY_exact q11EdgeS000G007082F00LogH0_exact q11EdgeS000G007082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F00LogDown = N3.frac (1160925225983) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G007082F00LogUp = N3.frac (1133716041) (1073741824) := rfl
  have hBridge6 : q11EdgeS000G007082F00LogY = N3.frac (61413598207) (2260436853759) := rfl
  have hBridge7 : q11EdgeS000G007082F00LogH0 = N3.frac (63866353501310360085114652051702320392963503691501859587694982748139929026843713424441752609283452515950893358916059896275932) (63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685) := rfl
  have hBridge8 : q11EdgeS000G007082F00LogP6 = N3.frac (2878554921189766095319682958257482593612527518754734942453091336087448285191077988196516989640198545327693206967816978035767398401) (17795432686972493396948998400081123357774220339498536425508775489299129170365979136544409743031012921327536347995548966592410983072038686612996116481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1160925225983 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1160925225982 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G007082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2260436853759 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2260436853758 rfl
  have hInt15 : (0 : Int) * 2260436853759 ≤ (61413598207 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61413598207 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G007082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (144330330979440838965418059344213682921936736308550111755531243388392863482593719442141336783002491424182808343624030530726013096976494915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61413598207 : Int) * (63866353501310360085114652051702320392963503691501859587694982748139929026843713424441752609283452515950893358916059896275932 : Int) * (144330330979440838965418059344213682921936736308550111755531243388392863482593719442141336783002491424182808343624030530726013096976494915 : Int) = (3922262572875702102273721562631854494983042965724856485112030351764062277868076333632517848021427810988371423287175543509436183452453924 : Int) * 2260436853759 * 63850636101347532827759679924110707223342509150833220515560595055066717157171601431083238181841089300345706921042504777130685 := rfl
  have hBridge21 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogH0) = N3.frac (3922262572875702102273721562631854494983042965724856485112030351764062277868076333632517848021427810988371423287175543509436183452453924) (144330330979440838965418059344213682921936736308550111755531243388392863482593719442141336783002491424182808343624030530726013096976494915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (144330330979440838965418059344213682921936736308550111755531243388392863482593719442141336783002491424182808343624030530726013096976494915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (144330330979440838965418059344213682921936736308550111755531243388392863482593719442141336783002491424182808343624030530726013096976494915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3922262572875702102273721562631854494983042965724856485112030351764062277868076333632517848021427810988371423287175543509436183452453924 : Int) * (144330330979440838965418059344213682921936736308550111755531243388392863482593719442141336783002491424182808343624030530726013096976494915 : Int) = (7844525145751404204547443125263708989966085931449712970224060703528124555736152667265035696042855621976742846574351087018872366904907848 : Int) * 1 * 144330330979440838965418059344213682921936736308550111755531243388392863482593719442141336783002491424182808343624030530726013096976494915 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogH0)) = N3.frac (7844525145751404204547443125263708989966085931449712970224060703528124555736152667265035696042855621976742846574351087018872366904907848) (144330330979440838965418059344213682921936736308550111755531243388392863482593719442141336783002491424182808343624030530726013096976494915) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17795432686972493396948998400081123357774220339498536425508775489299129170365979136544409743031012921327536347995548966592410983072038686612996116481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (40225451874220170481174796233265699213213524337295296513462314537876019313880613777981881018916768524248491651993771652180173281901635337213411533578797126702079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61413598207 : Int) * (2878554921189766095319682958257482593612527518754734942453091336087448285191077988196516989640198545327693206967816978035767398401 : Int) * (40225451874220170481174796233265699213213524337295296513462314537876019313880613777981881018916768524248491651993771652180173281901635337213411533578797126702079 : Int) = (176782415346730845378274272417050188855416029678533948734597418259547348402616011788302782958612334958460827762884804669001563080308708267007 : Int) * 2260436853759 * 17795432686972493396948998400081123357774220339498536425508775489299129170365979136544409743031012921327536347995548966592410983072038686612996116481 := rfl
  have hBridge31 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogP6) = N3.frac (176782415346730845378274272417050188855416029678533948734597418259547348402616011788302782958612334958460827762884804669001563080308708267007) (40225451874220170481174796233265699213213524337295296513462314537876019313880613777981881018916768524248491651993771652180173281901635337213411533578797126702079) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2260436853759 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61413598207 : Int) * (61413598207 : Int) * (5109574769831886752430081 : Int) = (3771630044730833614849 : Int) * 2260436853759 * 2260436853759 := rfl
  have hBridge36 : (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) = N3.frac (3771630044730833614849) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G007082F00LogY ^ 2) = (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogY) := pow_two q11EdgeS000G007082F00LogY
  have hBridge38 : (q11EdgeS000G007082F00LogY ^ 2) = N3.frac (3771630044730833614849) (5109574769831886752430081) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5109574769831886752430081 - (3771630044730833614849 : Int) * 1) * (5109574769831886752430081 : Int) = (5105803139787155918815232 : Int) * 1 * 5109574769831886752430081 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G007082F00LogY ^ 2)) = N3.frac (5105803139787155918815232) (5109574769831886752430081) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (40225451874220170481174796233265699213213524337295296513462314537876019313880613777981881018916768524248491651993771652180173281901635337213411533578797126702079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5109574769831886752430081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (40195759477164461146333818379337445847522035006954025980157595290213581311366320701745450546879927499336750321033530838720484328928763646346177627635281756684288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5105803139787155918815232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (176782415346730845378274272417050188855416029678533948734597418259547348402616011788302782958612334958460827762884804669001563080308708267007 : Int) * 5109574769831886752430081 * (40195759477164461146333818379337445847522035006954025980157595290213581311366320701745450546879927499336750321033530838720484328928763646346177627635281756684288 : Int) = (176782415346730845378274272417050188855416029678533948734597418259547348402616011788302782958612334958460827762884804669001563080308708267007 : Int) * 40225451874220170481174796233265699213213524337295296513462314537876019313880613777981881018916768524248491651993771652180173281901635337213411533578797126702079 * (5105803139787155918815232 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogP6) / ((1 : Rat) - (q11EdgeS000G007082F00LogY ^ 2))) = N3.frac (176782415346730845378274272417050188855416029678533948734597418259547348402616011788302782958612334958460827762884804669001563080308708267007) (40195759477164461146333818379337445847522035006954025980157595290213581311366320701745450546879927499336750321033530838720484328928763646346177627635281756684288) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (40195759477164461146333818379337445847522035006954025980157595290213581311366320701745450546879927499336750321033530838720484328928763646346177627635281756684288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20097879738582230573166909189668722923761017503477012990078797645106790655683160350872725273439963749668375160516765419360242164464381823173088813817640878342144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (176782415346730845378274272417050188855416029678533948734597418259547348402616011788302782958612334958460827762884804669001563080308708267007 : Int) * (20097879738582230573166909189668722923761017503477012990078797645106790655683160350872725273439963749668375160516765419360242164464381823173088813817640878342144 : Int) = (176782415346730845378274272417050188855416029678533948734597418259547348402616011788302782958612334958460827762884804669001563080308708267007 : Int) * 1 * 40195759477164461146333818379337445847522035006954025980157595290213581311366320701745450546879927499336750321033530838720484328928763646346177627635281756684288 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogP6) / ((1 : Rat) - (q11EdgeS000G007082F00LogY ^ 2)))) = N3.frac (176782415346730845378274272417050188855416029678533948734597418259547348402616011788302782958612334958460827762884804669001563080308708267007) (20097879738582230573166909189668722923761017503477012990078797645106790655683160350872725273439963749668375160516765419360242164464381823173088813817640878342144) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G007082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G007082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G007082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G007082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1073741824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1133716041 : Int) * 1099511627776 - (1160925225983 : Int) * 1073741824) * (1099511627776 : Int) = (1 : Int) * 1073741824 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G007082F00LogUp - q11EdgeS000G007082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1160925225983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1160925225983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1160925225983 : Int) = (1 : Int) * 1099511627776 * (1160925225983 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G007082F00LogUp - q11EdgeS000G007082F00LogDown) / q11EdgeS000G007082F00LogDown) = N3.frac (1) (1160925225983) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (144330330979440838965418059344213682921936736308550111755531243388392863482593719442141336783002491424182808343624030530726013096976494915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (20097879738582230573166909189668722923761017503477012990078797645106790655683160350872725273439963749668375160516765419360242164464381823173088813817640878342144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7844525145751404204547443125263708989966085931449712970224060703528124555736152667265035696042855621976742846574351087018872366904907848 : Int) * 20097879738582230573166909189668722923761017503477012990078797645106790655683160350872725273439963749668375160516765419360242164464381823173088813817640878342144 - (176782415346730845378274272417050188855416029678533948734597418259547348402616011788302782958612334958460827762884804669001563080308708267007 : Int) * 144330330979440838965418059344213682921936736308550111755531243388392863482593719442141336783002491424182808343624030530726013096976494915) * (1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920 : Int) = (60078901678975224740290874381084143530274004089536651320298476452752562276160747380603668725176691922254112301351457239458951261999202670443768708404720493425719 : Int) * 144330330979440838965418059344213682921936736308550111755531243388392863482593719442141336783002491424182808343624030530726013096976494915 * 20097879738582230573166909189668722923761017503477012990078797645106790655683160350872725273439963749668375160516765419360242164464381823173088813817640878342144 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogP6) / ((1 : Rat) - (q11EdgeS000G007082F00LogY ^ 2))))) = N3.frac (60078901678975224740290874381084143530274004089536651320298476452752562276160747380603668725176691922254112301351457239458951261999202670443768708404720493425719) (1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G007082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (105417574464990871574800491851022697525678249615787097402032267616355274778611547403144825939101982711006224997369966322404224304727649714900959468838715392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((60078901678975224740290874381084143530274004089536651320298476452752562276160747380603668725176691922254112301351457239458951261999202670443768708404720493425719 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920) * (105417574464990871574800491851022697525678249615787097402032267616355274778611547403144825939101982711006224997369966322404224304727649714900959468838715392000000000000000000000 : Int) = (224939254114543023413034901653261154290144175172458841772127621674756982798423338579801204852941821750397506064874621159991543407432264611656799714367574732782232335985461573767 : Int) * 1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogP6) / ((1 : Rat) - (q11EdgeS000G007082F00LogY ^ 2))))) + ((q11EdgeS000G007082F00LogK : Rat) * L2.lo)) = N3.frac (224939254114543023413034901653261154290144175172458841772127621674756982798423338579801204852941821750397506064874621159991543407432264611656799714367574732782232335985461573767) (105417574464990871574800491851022697525678249615787097402032267616355274778611547403144825939101982711006224997369966322404224304727649714900959468838715392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (144330330979440838965418059344213682921936736308550111755531243388392863482593719442141336783002491424182808343624030530726013096976494915 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (20097879738582230573166909189668722923761017503477012990078797645106790655683160350872725273439963749668375160516765419360242164464381823173088813817640878342144 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7844525145751404204547443125263708989966085931449712970224060703528124555736152667265035696042855621976742846574351087018872366904907848 : Int) * 20097879738582230573166909189668722923761017503477012990078797645106790655683160350872725273439963749668375160516765419360242164464381823173088813817640878342144 + (176782415346730845378274272417050188855416029678533948734597418259547348402616011788302782958612334958460827762884804669001563080308708267007 : Int) * 144330330979440838965418059344213682921936736308550111755531243388392863482593719442141336783002491424182808343624030530726013096976494915) * (1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920 : Int) = (60078901678975224759736940069224536521884174055412172094394239717391296636966463389153877049464453218967418426798814084889642315916531184033940647238678402796489 : Int) * 144330330979440838965418059344213682921936736308550111755531243388392863482593719442141336783002491424182808343624030530726013096976494915 * 20097879738582230573166909189668722923761017503477012990078797645106790655683160350872725273439963749668375160516765419360242164464381823173088813817640878342144 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogP6) / ((1 : Rat) - (q11EdgeS000G007082F00LogY ^ 2))))) = N3.frac (60078901678975224759736940069224536521884174055412172094394239717391296636966463389153877049464453218967418426798814084889642315916531184033940647238678402796489) (1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1160925225983 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((60078901678975224759736940069224536521884174055412172094394239717391296636966463389153877049464453218967418426798814084889642315916531184033940647238678402796489 : Int) * 1160925225983 + (1 : Int) * 1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920) * (1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920 : Int) = (60078901679927382022652863092671483911095594176989795651656880605968041859304045839827847261702271698111432582605614405444600868875262063093880572446694223350729 : Int) * 1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920 * 1160925225983 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogP6) / ((1 : Rat) - (q11EdgeS000G007082F00LogY ^ 2))))) + ((q11EdgeS000G007082F00LogUp - q11EdgeS000G007082F00LogDown) / q11EdgeS000G007082F00LogDown)) = N3.frac (60078901679927382022652863092671483911095594176989795651656880605968041859304045839827847261702271698111432582605614405444600868875262063093880572446694223350729) (1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G007082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (105417574464990871574800491851022697525678249615787097402032267616355274778611547403144825939101982711006224997369966322404224304727649714900959468838715392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((60078901679927382022652863092671483911095594176989795651656880605968041859304045839827847261702271698111432582605614405444600868875262063093880572446694223350729 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920) * (105417574464990871574800491851022697525678249615787097402032267616355274778611547403144825939101982711006224997369966322404224304727649714900959468838715392000000000000000000000 : Int) = (224939254114633828207887934611144360507470733295451212722233190755232712428560429269523914412831929976577708544367929340293298502757861009709449386034539905621260661474497251193 : Int) * 1105383385622022681524180005431779760806855962691235714454333870480873486062573819297999890039198006231760633828422098064813319045541000274519884759970248308817920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogP6) / ((1 : Rat) - (q11EdgeS000G007082F00LogY ^ 2))))) + ((q11EdgeS000G007082F00LogUp - q11EdgeS000G007082F00LogDown) / q11EdgeS000G007082F00LogDown)) + ((q11EdgeS000G007082F00LogK : Rat) * L2.hi)) = N3.frac (224939254114633828207887934611144360507470733295451212722233190755232712428560429269523914412831929976577708544367929340293298502757861009709449386034539905621260661474497251193) (105417574464990871574800491851022697525678249615787097402032267616355274778611547403144825939101982711006224997369966322404224304727649714900959468838715392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (105417574464990871574800491851022697525678249615787097402032267616355274778611547403144825939101982711006224997369966322404224304727649714900959468838715392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2346129919013 : Int) * 105417574464990871574800491851022697525678249615787097402032267616355274778611547403144825939101982711006224997369966322404224304727649714900959468838715392000000000000000000000 ≤ (224939254114543023413034901653261154290144175172458841772127621674756982798423338579801204852941821750397506064874621159991543407432264611656799714367574732782232335985461573767 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 104574895679522175004797485240800578612925447155359050051206035337605474698821880328776767285642631622671742992875002800643780982307780260533109042803956974397796043252870152192 rfl
  have hInt114 : (224939254114543023413034901653261154290144175172458841772127621674756982798423338579801204852941821750397506064874621159991543407432264611656799714367574732782232335985461573767 : Int) * 1099511627776 < ((2346129919013 : Int)+1) * 105417574464990871574800491851022697525678249615787097402032267616355274778611547403144825939101982711006224997369966322404224304727649714900959468838715392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 842678785468696570003006610222118912752802460428047350826232278749800079789667074368058653459351088334482004494963521760443322419869454367850426034758417602203956747129847807 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogP6) / ((1 : Rat) - (q11EdgeS000G007082F00LogY ^ 2))))) + ((q11EdgeS000G007082F00LogK : Rat) * L2.lo))) = N3.frac (2346129919013) 1099511627776 := root129_rdn_cert (2346129919013 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (105417574464990871574800491851022697525678249615787097402032267616355274778611547403144825939101982711006224997369966322404224304727649714900959468838715392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2346129919015 : Int)-1) * 105417574464990871574800491851022697525678249615787097402032267616355274778611547403144825939101982711006224997369966322404224304727649714900959468838715392000000000000000000000 < (224939254114633828207887934611144360507470733295451212722233190755232712428560429269523914412831929976577708544367929340293298502757861009709449386034539905621260661474497251193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98998249013255317642737112696385417854064192919761891365858793814557210210161275193681396794743055844624055018304280209388101018451407590048974128106458963018964970452987936767 rfl
  have hInt118 : (224939254114633828207887934611144360507470733295451212722233190755232712428560429269523914412831929976577708544367929340293298502757861009709449386034539905621260661474497251193 : Int) * 1099511627776 ≤ (2346129919015 : Int) * 105417574464990871574800491851022697525678249615787097402032267616355274778611547403144825939101982711006224997369966322404224304727649714900959468838715392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6419325451735553932063379154637279671614056696025206036173473801798064568450272209463429144358926866382169979065686113016123286276242124851985340732256428981035029547012063232 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogP6) / ((1 : Rat) - (q11EdgeS000G007082F00LogY ^ 2))))) + ((q11EdgeS000G007082F00LogUp - q11EdgeS000G007082F00LogDown) / q11EdgeS000G007082F00LogDown)) + ((q11EdgeS000G007082F00LogK : Rat) * L2.hi))) = N3.frac (2346129919015) 1099511627776 := root129_rup_cert (2346129919015 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G007082F00LogPositive.lo = N3.frac (2346129919013) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G007082F00LogPositive.hi = N3.frac (2346129919015) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2346129919013 : Int) * 1099511627776 = (2346129919013 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogP6) / ((1 : Rat) - (q11EdgeS000G007082F00LogY ^ 2))))) + ((q11EdgeS000G007082F00LogK : Rat) * L2.lo))) = q11EdgeS000G007082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2346129919015 : Int) * 1099511627776 = (2346129919015 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G007082F00LogY * q11EdgeS000G007082F00LogP6) / ((1 : Rat) - (q11EdgeS000G007082F00LogY ^ 2))))) + ((q11EdgeS000G007082F00LogUp - q11EdgeS000G007082F00LogDown) / q11EdgeS000G007082F00LogDown)) + ((q11EdgeS000G007082F00LogK : Rat) * L2.hi))) = q11EdgeS000G007082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G007082F00LogValue : QI := ⟨((2346129919013 : Rat) / 1099511627776), ((2346129919015 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G007082F00LogValue_exact : logI q11EdgeS000G007082F00LogArgument = q11EdgeS000G007082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G007082F00LogArgument q11EdgeS000G007082F00LogK q11EdgeS000G007082F00LogPositive q11EdgeS000G007082F00LogValue q11EdgeS000G007082F00LogK_exact q11EdgeS000G007082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F00LogArgument = N3.frac (211185044456644822187081380487721263223315561) (25001654585010863733774739594080414025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25001654585010863733774739594080414025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25001654585010863733774739594080414024999999 rfl
  have hInt7 : (0 : Int) * 25001654585010863733774739594080414025000000 < (211185044456644822187081380487721263223315561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211185044456644822187081380487721263223315560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G007082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082F00LogPositive.lo = N3.frac (2346129919013) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G007082F00LogPositive.hi = N3.frac (2346129919015) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G007082F00LogValue.lo = N3.frac (2346129919013) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G007082F00LogValue.hi = N3.frac (2346129919015) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2346129919013 : Int) * 1099511627776 = (2346129919013 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G007082F00LogPositive.lo = q11EdgeS000G007082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2346129919015 : Int) * 1099511627776 = (2346129919015 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G007082F00LogPositive.hi = q11EdgeS000G007082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G007082F00AtanMagnitude : Rat := ((4844019292142027062223 : Rat) / 21955340650000000000)
def q11EdgeS000G007082F00AtanReduced : Rat := ((21955340650000000000 : Rat) / 4844019292142027062223)
def q11EdgeS000G007082F00AtanRatio : Rat := ((21955340650000000000 : Rat) / 4844019292142027062223)
def q11EdgeS000G007082F00AtanDown : Rat := ((1245874081 : Rat) / 274877906944)
def q11EdgeS000G007082F00AtanUp : Rat := ((4983496325 : Rat) / 1099511627776)
def q11EdgeS000G007082F00AtanIndex : Nat := 0
theorem q11EdgeS000G007082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G007082F00AtanArgument = q11EdgeS000G007082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G007082F00AtanArgument = N3.frac (4844019292142027062223) (21955340650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt5 : (0 : Int) * 21955340650000000000 ≤ (4844019292142027062223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4844019292142027062223 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G007082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G007082F00AtanMagnitude = N3.frac (4844019292142027062223) (21955340650000000000) := rfl
  have hInt8 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4844019292142027062223 : Int) * 21955340650000000000 = (4844019292142027062223 : Int) * 21955340650000000000 := rfl
  have hBridge11 : q11EdgeS000G007082F00AtanArgument = q11EdgeS000G007082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G007082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G007082F00AtanMagnitude = q11EdgeS000G007082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G007082F00AtanMagnitude = N3.frac (4844019292142027062223) (21955340650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt5 : (1 : Int) * 21955340650000000000 < (4844019292142027062223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4822063951492027062222 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G007082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21955340650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4844019292142027062223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4844019292142027062223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21955340650000000000 * (4844019292142027062223 : Int) = (21955340650000000000 : Int) * 1 * (4844019292142027062223 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G007082F00AtanMagnitude) = N3.frac (21955340650000000000) (4844019292142027062223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G007082F00AtanReduced = N3.frac (21955340650000000000) (4844019292142027062223) := rfl
  have hInt14 : (4844019292142027062223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4844019292142027062223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21955340650000000000 : Int) * 4844019292142027062223 = (21955340650000000000 : Int) * 4844019292142027062223 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G007082F00AtanMagnitude) = q11EdgeS000G007082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G007082F00AtanIndex_exact : atIdx q11EdgeS000G007082F00AtanReduced = q11EdgeS000G007082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G007082F00AtanReduced = N3.frac (21955340650000000000) (4844019292142027062223) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4844019292142027062223 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4844019292142027062222 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21955340650000000000 : Int) * 8 < (1 : Int) * 4844019292142027062223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4668376566942027062222 rfl
  have hBridge13 : q11EdgeS000G007082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G007082F00AtanIndex]
theorem q11EdgeS000G007082F00AtanRatio_exact : (q11EdgeS000G007082F00AtanReduced - (q11EdgeS000G007082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G007082F00AtanReduced * ((q11EdgeS000G007082F00AtanIndex : Rat) / 4)) = q11EdgeS000G007082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G007082F00AtanReduced = N3.frac (21955340650000000000) (4844019292142027062223) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G007082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G007082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G007082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G007082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4844019292142027062223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4844019292142027062223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21955340650000000000 : Int) * 1 - (0 : Int) * 4844019292142027062223) * (4844019292142027062223 : Int) = (21955340650000000000 : Int) * 4844019292142027062223 * 1 := rfl
  have hBridge16 : (q11EdgeS000G007082F00AtanReduced - ((q11EdgeS000G007082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21955340650000000000) (4844019292142027062223) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4844019292142027062223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21955340650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4844019292142027062223 * 1 := rfl
  have hBridge22 : (q11EdgeS000G007082F00AtanReduced * ((q11EdgeS000G007082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G007082F00AtanReduced * ((q11EdgeS000G007082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4844019292142027062223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4844019292142027062223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21955340650000000000 : Int) * 1 * (4844019292142027062223 : Int) = (21955340650000000000 : Int) * 4844019292142027062223 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082F00AtanReduced - ((q11EdgeS000G007082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082F00AtanReduced * ((q11EdgeS000G007082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21955340650000000000) (4844019292142027062223) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G007082F00AtanRatio = N3.frac (21955340650000000000) (4844019292142027062223) := rfl
  have hInt35 : (4844019292142027062223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4844019292142027062223 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21955340650000000000 : Int) * 4844019292142027062223 = (21955340650000000000 : Int) * 4844019292142027062223 := rfl
  have hBridge38 : ((q11EdgeS000G007082F00AtanReduced - ((q11EdgeS000G007082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G007082F00AtanReduced * ((q11EdgeS000G007082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G007082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G007082F00AtanDown_exact : rdn q11EdgeS000G007082F00AtanRatio = q11EdgeS000G007082F00AtanDown := by
  have hBridge1 : q11EdgeS000G007082F00AtanRatio = N3.frac (21955340650000000000) (4844019292142027062223) := rfl
  have hInt2 : 0 < (4844019292142027062223 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (4983496324 : Int) * 4844019292142027062223 ≤ (21955340650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 683207943903160231748 rfl
  have hInt4 : (21955340650000000000 : Int) * 1099511627776 < ((4983496324 : Int)+1) * 4844019292142027062223 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4160811348238866830474 rfl
  have hBridge5 : (rdn q11EdgeS000G007082F00AtanRatio) = N3.frac (4983496324) 1099511627776 := root129_rdn_cert (4983496324 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4983496324 : Int) * 274877906944 = (1245874081 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G007082F00AtanRatio) = q11EdgeS000G007082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G007082F00AtanUp_exact : rup q11EdgeS000G007082F00AtanRatio = q11EdgeS000G007082F00AtanUp := by
  have hBridge1 : q11EdgeS000G007082F00AtanRatio = N3.frac (21955340650000000000) (4844019292142027062223) := rfl
  have hInt2 : 0 < (4844019292142027062223 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((4983496325 : Int)-1) * 4844019292142027062223 < (21955340650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 683207943903160231747 rfl
  have hInt4 : (21955340650000000000 : Int) * 1099511627776 ≤ (4983496325 : Int) * 4844019292142027062223 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4160811348238866830475 rfl
  have hBridge5 : (rup q11EdgeS000G007082F00AtanRatio) = N3.frac (4983496325) 1099511627776 := root129_rup_cert (4983496325 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G007082F00AtanUp = N3.frac (4983496325) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4983496325 : Int) * 1099511627776 = (4983496325 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G007082F00AtanRatio) = q11EdgeS000G007082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G007082F00AtanH0 : Rat := ((8532938535866868665282358211035165012077671450487761259505817055070359444978212901210025456502724084154587733247643653 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS000G007082F00AtanH1 : Rat := ((37643960846726955871854715038397252372325693886975657324715123857207413251820662807458413764667 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS000G007082F00AtanH2 : Rat := ((298927502268902437259741000571885811572434565388450905457489695735955333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS000G007082F00AtanH3 : Rat := ((565181055819861142316151142930175789193362188735 : Rat) / (693 * 2 ^ 152))
def q11EdgeS000G007082F00AtanH4 : Rat := ((831122531165026189259447 : Rat) / (99 * 2 ^ 76))
def q11EdgeS000G007082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G007082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G007082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G007082F00AtanP1 : Rat := ((1552202225707594561 : Rat) / (1 * 2 ^ 76))
def q11EdgeS000G007082F00AtanP2 : Rat := ((2409331749491610329464886512756782721 : Rat) / (1 * 2 ^ 152))
def q11EdgeS000G007082F00AtanP3 : Rat := ((3739770104028850213813257888734340760286710794238380481 : Rat) / (1 * 2 ^ 228))
def q11EdgeS000G007082F00AtanP4 : Rat := ((5804879479108303751073883227770194513783986828647812721587838390804163841 : Rat) / (1 * 2 ^ 304))
def q11EdgeS000G007082F00AtanP5 : Rat := ((9010346847436251245070276549730855394097611320663417256678779549488804382344764975044468801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS000G007082F00AtanP6 : Rat := ((13985880430987957150226491717098762643226963449859926015513658689500465108201603222706214070020049081721791361 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS000G007082F00AtanH6_exact : hsum (-q11EdgeS000G007082F00AtanDown ^ 2) 6 0 = q11EdgeS000G007082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1245874081 : Int) * (1245874081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1552202225707594561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00AtanDown ^ 2) = (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) := pow_two q11EdgeS000G007082F00AtanDown
  have hBridge8 : (q11EdgeS000G007082F00AtanDown ^ 2) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F00AtanDown ^ 2)) = N3.frac (-1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G007082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G007082F00AtanH5_exact : hsum (-q11EdgeS000G007082F00AtanDown ^ 2) 5 1 = q11EdgeS000G007082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1245874081 : Int) * (1245874081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1552202225707594561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00AtanDown ^ 2) = (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) := pow_two q11EdgeS000G007082F00AtanDown
  have hBridge8 : (q11EdgeS000G007082F00AtanDown ^ 2) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F00AtanDown ^ 2)) = N3.frac (-1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1552202225707594561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH6)) = q11EdgeS000G007082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F00AtanDown ^ 2) 5 0 q11EdgeS000G007082F00AtanH6 q11EdgeS000G007082F00AtanH5 q11EdgeS000G007082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2b48ea37850d3cbd : q11EdgeS000G007082F00AtanH4 = N3.frac (831122531165026189259447) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F00AtanH4_exact : hsum (-q11EdgeS000G007082F00AtanDown ^ 2) 4 2 = q11EdgeS000G007082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1245874081 : Int) * (1245874081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1552202225707594561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00AtanDown ^ 2) = (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) := pow_two q11EdgeS000G007082F00AtanDown
  have hBridge8 : (q11EdgeS000G007082F00AtanDown ^ 2) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F00AtanDown ^ 2)) = N3.frac (-1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F00AtanH4 = N3.frac (831122531165026189259447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2b48ea37850d3cbd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1552202225707594561 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1552202225707594561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH5) = N3.frac (-1552202225707594561) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1552202225707594561 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (831122531165026189259447 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH5)) = N3.frac (831122531165026189259447) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (831122531165026189259447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (831122531165026189259447 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH5)) = q11EdgeS000G007082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F00AtanDown ^ 2) 4 1 q11EdgeS000G007082F00AtanH5 q11EdgeS000G007082F00AtanH4 q11EdgeS000G007082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_88c14eece11e2960 : q11EdgeS000G007082F00AtanH3 = N3.frac (565181055819861142316151142930175789193362188735) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F00AtanH3_exact : hsum (-q11EdgeS000G007082F00AtanDown ^ 2) 3 3 = q11EdgeS000G007082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1245874081 : Int) * (1245874081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1552202225707594561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00AtanDown ^ 2) = (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) := pow_two q11EdgeS000G007082F00AtanDown
  have hBridge8 : (q11EdgeS000G007082F00AtanDown ^ 2) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F00AtanDown ^ 2)) = N3.frac (-1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F00AtanH3 = N3.frac (565181055819861142316151142930175789193362188735) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_88c14eece11e2960
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F00AtanH4 = N3.frac (831122531165026189259447) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_2b48ea37850d3cbd
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1552202225707594561 : Int) * (831122531165026189259447 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-1290070242710083275728710260612116315067767 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH4) = N3.frac (-1290070242710083275728710260612116315067767) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-1290070242710083275728710260612116315067767 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (565181055819861142316151142930175789193362188735 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH4)) = N3.frac (565181055819861142316151142930175789193362188735) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (565181055819861142316151142930175789193362188735 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (565181055819861142316151142930175789193362188735 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH4)) = q11EdgeS000G007082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F00AtanDown ^ 2) 3 2 q11EdgeS000G007082F00AtanH4 q11EdgeS000G007082F00AtanH3 q11EdgeS000G007082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a8a9d67f77a87560 : q11EdgeS000G007082F00AtanH2 = N3.frac (298927502268902437259741000571885811572434565388450905457489695735955333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F00AtanH2_exact : hsum (-q11EdgeS000G007082F00AtanDown ^ 2) 2 4 = q11EdgeS000G007082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1245874081 : Int) * (1245874081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1552202225707594561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00AtanDown ^ 2) = (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) := pow_two q11EdgeS000G007082F00AtanDown
  have hBridge8 : (q11EdgeS000G007082F00AtanDown ^ 2) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F00AtanDown ^ 2)) = N3.frac (-1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F00AtanH2 = N3.frac (298927502268902437259741000571885811572434565388450905457489695735955333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a8a9d67f77a87560
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F00AtanH3 = N3.frac (565181055819861142316151142930175789193362188735) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_88c14eece11e2960
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1552202225707594561 : Int) * (565181055819861142316151142930175789193362188735 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-877275292771356705372542597570667370818393735792442597426941470335 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH3) = N3.frac (-877275292771356705372542597570667370818393735792442597426941470335) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-877275292771356705372542597570667370818393735792442597426941470335 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (298927502268902437259741000571885811572434565388450905457489695735955333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH3)) = N3.frac (298927502268902437259741000571885811572434565388450905457489695735955333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (298927502268902437259741000571885811572434565388450905457489695735955333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (298927502268902437259741000571885811572434565388450905457489695735955333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH3)) = q11EdgeS000G007082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F00AtanDown ^ 2) 2 3 q11EdgeS000G007082F00AtanH3 q11EdgeS000G007082F00AtanH2 q11EdgeS000G007082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2508471b43e8770f : q11EdgeS000G007082F00AtanH1 = N3.frac (37643960846726955871854715038397252372325693886975657324715123857207413251820662807458413764667) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F00AtanH1_exact : hsum (-q11EdgeS000G007082F00AtanDown ^ 2) 1 5 = q11EdgeS000G007082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1245874081 : Int) * (1245874081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1552202225707594561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00AtanDown ^ 2) = (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) := pow_two q11EdgeS000G007082F00AtanDown
  have hBridge8 : (q11EdgeS000G007082F00AtanDown ^ 2) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F00AtanDown ^ 2)) = N3.frac (-1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F00AtanH1 = N3.frac (37643960846726955871854715038397252372325693886975657324715123857207413251820662807458413764667) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2508471b43e8770f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F00AtanH2 = N3.frac (298927502268902437259741000571885811572434565388450905457489695735955333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a8a9d67f77a87560
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1552202225707594561 : Int) * (298927502268902437259741000571885811572434565388450905457489695735955333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-463995934347002386161283408056043905442027970844587040751646861553167805799522810769743813 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH2) = N3.frac (-463995934347002386161283408056043905442027970844587040751646861553167805799522810769743813) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-463995934347002386161283408056043905442027970844587040751646861553167805799522810769743813 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37643960846726955871854715038397252372325693886975657324715123857207413251820662807458413764667 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH2)) = N3.frac (37643960846726955871854715038397252372325693886975657324715123857207413251820662807458413764667) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37643960846726955871854715038397252372325693886975657324715123857207413251820662807458413764667 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37643960846726955871854715038397252372325693886975657324715123857207413251820662807458413764667 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH2)) = q11EdgeS000G007082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F00AtanDown ^ 2) 1 4 q11EdgeS000G007082F00AtanH2 q11EdgeS000G007082F00AtanH1 q11EdgeS000G007082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_aabd46e02fbda510 : q11EdgeS000G007082F00AtanH0 = N3.frac (8532938535866868665282358211035165012077671450487761259505817055070359444978212901210025456502724084154587733247643653) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F00AtanH0_exact : hsum (-q11EdgeS000G007082F00AtanDown ^ 2) 0 6 = q11EdgeS000G007082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1245874081 : Int) * (1245874081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1552202225707594561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G007082F00AtanDown ^ 2) = (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) := pow_two q11EdgeS000G007082F00AtanDown
  have hBridge8 : (q11EdgeS000G007082F00AtanDown ^ 2) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G007082F00AtanDown ^ 2)) = N3.frac (-1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G007082F00AtanH0 = N3.frac (8532938535866868665282358211035165012077671450487761259505817055070359444978212901210025456502724084154587733247643653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_aabd46e02fbda510
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G007082F00AtanH1 = N3.frac (37643960846726955871854715038397252372325693886975657324715123857207413251820662807458413764667) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2508471b43e8770f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1552202225707594561 : Int) * (37643960846726955871854715038397252372325693886975657324715123857207413251820662807458413764667 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-58431039810739126821410652186352584909585272412034521735235286604676161651771824376579320790459307597640903176187 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH1) = N3.frac (-58431039810739126821410652186352584909585272412034521735235286604676161651771824376579320790459307597640903176187) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-58431039810739126821410652186352584909585272412034521735235286604676161651771824376579320790459307597640903176187 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8532938535866868665282358211035165012077671450487761259505817055070359444978212901210025456502724084154587733247643653 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH1)) = N3.frac (8532938535866868665282358211035165012077671450487761259505817055070359444978212901210025456502724084154587733247643653) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8532938535866868665282358211035165012077671450487761259505817055070359444978212901210025456502724084154587733247643653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8532938535866868665282358211035165012077671450487761259505817055070359444978212901210025456502724084154587733247643653 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G007082F00AtanDown ^ 2)) * q11EdgeS000G007082F00AtanH1)) = q11EdgeS000G007082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G007082F00AtanDown ^ 2) 0 5 q11EdgeS000G007082F00AtanH1 q11EdgeS000G007082F00AtanH0 q11EdgeS000G007082F00AtanH1_exact hBridge33
theorem q11EdgeS000G007082F00AtanP0_exact : (q11EdgeS000G007082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G007082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G007082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G007082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_83236cb2dc5385bb : q11EdgeS000G007082F00AtanP1 = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F00AtanP1_exact : (q11EdgeS000G007082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G007082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G007082F00AtanP1 = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_83236cb2dc5385bb
  have hBridge2 : q11EdgeS000G007082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1245874081 : Int) * (1245874081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1552202225707594561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F00AtanDown ^ 2) = (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) := pow_two q11EdgeS000G007082F00AtanDown
  have hBridge10 : (q11EdgeS000G007082F00AtanDown ^ 2) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1552202225707594561 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1552202225707594561 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F00AtanP0 * (q11EdgeS000G007082F00AtanDown ^ 2)) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1552202225707594561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1552202225707594561 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F00AtanP0 * (q11EdgeS000G007082F00AtanDown ^ 2)) = q11EdgeS000G007082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F00AtanDown ^ 2) 0 q11EdgeS000G007082F00AtanP0 q11EdgeS000G007082F00AtanP1 q11EdgeS000G007082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3d2443e4feb63f4f : q11EdgeS000G007082F00AtanP2 = N3.frac (2409331749491610329464886512756782721) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F00AtanP2_exact : (q11EdgeS000G007082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G007082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G007082F00AtanP2 = N3.frac (2409331749491610329464886512756782721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3d2443e4feb63f4f
  have hBridge2 : q11EdgeS000G007082F00AtanP1 = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_83236cb2dc5385bb
  have hBridge3 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1245874081 : Int) * (1245874081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1552202225707594561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F00AtanDown ^ 2) = (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) := pow_two q11EdgeS000G007082F00AtanDown
  have hBridge10 : (q11EdgeS000G007082F00AtanDown ^ 2) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1552202225707594561 : Int) * (1552202225707594561 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (2409331749491610329464886512756782721 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F00AtanP1 * (q11EdgeS000G007082F00AtanDown ^ 2)) = N3.frac (2409331749491610329464886512756782721) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2409331749491610329464886512756782721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (2409331749491610329464886512756782721 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F00AtanP1 * (q11EdgeS000G007082F00AtanDown ^ 2)) = q11EdgeS000G007082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F00AtanDown ^ 2) 1 q11EdgeS000G007082F00AtanP1 q11EdgeS000G007082F00AtanP2 q11EdgeS000G007082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f0f442d5add97be9 : q11EdgeS000G007082F00AtanP3 = N3.frac (3739770104028850213813257888734340760286710794238380481) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F00AtanP3_exact : (q11EdgeS000G007082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G007082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G007082F00AtanP3 = N3.frac (3739770104028850213813257888734340760286710794238380481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f0f442d5add97be9
  have hBridge2 : q11EdgeS000G007082F00AtanP2 = N3.frac (2409331749491610329464886512756782721) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_3d2443e4feb63f4f
  have hBridge3 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1245874081 : Int) * (1245874081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1552202225707594561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F00AtanDown ^ 2) = (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) := pow_two q11EdgeS000G007082F00AtanDown
  have hBridge10 : (q11EdgeS000G007082F00AtanDown ^ 2) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2409331749491610329464886512756782721 : Int) * (1552202225707594561 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (3739770104028850213813257888734340760286710794238380481 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F00AtanP2 * (q11EdgeS000G007082F00AtanDown ^ 2)) = N3.frac (3739770104028850213813257888734340760286710794238380481) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3739770104028850213813257888734340760286710794238380481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (3739770104028850213813257888734340760286710794238380481 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F00AtanP2 * (q11EdgeS000G007082F00AtanDown ^ 2)) = q11EdgeS000G007082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F00AtanDown ^ 2) 2 q11EdgeS000G007082F00AtanP2 q11EdgeS000G007082F00AtanP3 q11EdgeS000G007082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_06e429b0c27c770c : q11EdgeS000G007082F00AtanP4 = N3.frac (5804879479108303751073883227770194513783986828647812721587838390804163841) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F00AtanP4_exact : (q11EdgeS000G007082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G007082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G007082F00AtanP4 = N3.frac (5804879479108303751073883227770194513783986828647812721587838390804163841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_06e429b0c27c770c
  have hBridge2 : q11EdgeS000G007082F00AtanP3 = N3.frac (3739770104028850213813257888734340760286710794238380481) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f0f442d5add97be9
  have hBridge3 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1245874081 : Int) * (1245874081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1552202225707594561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F00AtanDown ^ 2) = (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) := pow_two q11EdgeS000G007082F00AtanDown
  have hBridge10 : (q11EdgeS000G007082F00AtanDown ^ 2) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3739770104028850213813257888734340760286710794238380481 : Int) * (1552202225707594561 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (5804879479108303751073883227770194513783986828647812721587838390804163841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F00AtanP3 * (q11EdgeS000G007082F00AtanDown ^ 2)) = N3.frac (5804879479108303751073883227770194513783986828647812721587838390804163841) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5804879479108303751073883227770194513783986828647812721587838390804163841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (5804879479108303751073883227770194513783986828647812721587838390804163841 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F00AtanP3 * (q11EdgeS000G007082F00AtanDown ^ 2)) = q11EdgeS000G007082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F00AtanDown ^ 2) 3 q11EdgeS000G007082F00AtanP3 q11EdgeS000G007082F00AtanP4 q11EdgeS000G007082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_51903ec85e6cc6aa : q11EdgeS000G007082F00AtanP5 = N3.frac (9010346847436251245070276549730855394097611320663417256678779549488804382344764975044468801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F00AtanP5_exact : (q11EdgeS000G007082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G007082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G007082F00AtanP5 = N3.frac (9010346847436251245070276549730855394097611320663417256678779549488804382344764975044468801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_51903ec85e6cc6aa
  have hBridge2 : q11EdgeS000G007082F00AtanP4 = N3.frac (5804879479108303751073883227770194513783986828647812721587838390804163841) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_06e429b0c27c770c
  have hBridge3 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1245874081 : Int) * (1245874081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1552202225707594561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F00AtanDown ^ 2) = (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) := pow_two q11EdgeS000G007082F00AtanDown
  have hBridge10 : (q11EdgeS000G007082F00AtanDown ^ 2) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5804879479108303751073883227770194513783986828647812721587838390804163841 : Int) * (1552202225707594561 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (9010346847436251245070276549730855394097611320663417256678779549488804382344764975044468801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F00AtanP4 * (q11EdgeS000G007082F00AtanDown ^ 2)) = N3.frac (9010346847436251245070276549730855394097611320663417256678779549488804382344764975044468801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9010346847436251245070276549730855394097611320663417256678779549488804382344764975044468801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (9010346847436251245070276549730855394097611320663417256678779549488804382344764975044468801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F00AtanP4 * (q11EdgeS000G007082F00AtanDown ^ 2)) = q11EdgeS000G007082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F00AtanDown ^ 2) 4 q11EdgeS000G007082F00AtanP4 q11EdgeS000G007082F00AtanP5 q11EdgeS000G007082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5471846e5f68aa79 : q11EdgeS000G007082F00AtanP6 = N3.frac (13985880430987957150226491717098762643226963449859926015513658689500465108201603222706214070020049081721791361) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F00AtanP6_exact : (q11EdgeS000G007082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G007082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G007082F00AtanP6 = N3.frac (13985880430987957150226491717098762643226963449859926015513658689500465108201603222706214070020049081721791361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5471846e5f68aa79
  have hBridge2 : q11EdgeS000G007082F00AtanP5 = N3.frac (9010346847436251245070276549730855394097611320663417256678779549488804382344764975044468801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_51903ec85e6cc6aa
  have hBridge3 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1245874081 : Int) * (1245874081 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1552202225707594561 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G007082F00AtanDown ^ 2) = (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanDown) := pow_two q11EdgeS000G007082F00AtanDown
  have hBridge10 : (q11EdgeS000G007082F00AtanDown ^ 2) = N3.frac (1552202225707594561) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9010346847436251245070276549730855394097611320663417256678779549488804382344764975044468801 : Int) * (1552202225707594561 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (13985880430987957150226491717098762643226963449859926015513658689500465108201603222706214070020049081721791361 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G007082F00AtanP5 * (q11EdgeS000G007082F00AtanDown ^ 2)) = N3.frac (13985880430987957150226491717098762643226963449859926015513658689500465108201603222706214070020049081721791361) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13985880430987957150226491717098762643226963449859926015513658689500465108201603222706214070020049081721791361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (13985880430987957150226491717098762643226963449859926015513658689500465108201603222706214070020049081721791361 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G007082F00AtanP5 * (q11EdgeS000G007082F00AtanDown ^ 2)) = q11EdgeS000G007082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G007082F00AtanDown ^ 2) 5 q11EdgeS000G007082F00AtanP5 q11EdgeS000G007082F00AtanP6 q11EdgeS000G007082F00AtanP5_exact hBridge19
def q11EdgeS000G007082F00AtanSeries : QI := ⟨((10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759 : Rat) / (45045 * 2 ^ 494)), ((10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G007082F00AtanShifted : QI := ⟨((10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759 : Rat) / (45045 * 2 ^ 494)), ((10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS000G007082F00AtanPositive : QI := ⟨((68827099550224217040074735009781114958618262661352588078247451982111449536364704194557555729274133996841060341437489602738060375377173401701072173955887146423712133563 : Rat) / (859165191650390625 * 2 ^ 494)), ((68827099550264183410333387526384362525816034904563162069301929071571737378288452831560027596404651788256148471660223371489043564524238263440741400471487016405250166341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS000G007082F00AtanValue : QI := ⟨((1722125363979 : Rat) / 1099511627776), ((1722125363981 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5fc159ab33b165e5 : q11EdgeS000G007082F00AtanSeries.lo = N3.frac (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce9e1210463511db : q11EdgeS000G007082F00AtanSeries.hi = N3.frac (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F00AtanSeries_exact : atser q11EdgeS000G007082F00AtanRatio = q11EdgeS000G007082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G007082F00AtanRatio q11EdgeS000G007082F00AtanDown q11EdgeS000G007082F00AtanUp q11EdgeS000G007082F00AtanH0 q11EdgeS000G007082F00AtanP6 q11EdgeS000G007082F00AtanSeries
    q11EdgeS000G007082F00AtanDown_exact q11EdgeS000G007082F00AtanUp_exact q11EdgeS000G007082F00AtanH0_exact q11EdgeS000G007082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F00AtanDown = N3.frac (1245874081) (274877906944) := rfl
  have hBridge5 : q11EdgeS000G007082F00AtanUp = N3.frac (4983496325) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G007082F00AtanH0 = N3.frac (8532938535866868665282358211035165012077671450487761259505817055070359444978212901210025456502724084154587733247643653) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_aabd46e02fbda510
  have hBridge7 : q11EdgeS000G007082F00AtanP6 = N3.frac (13985880430987957150226491717098762643226963449859926015513658689500465108201603222706214070020049081721791361) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5471846e5f68aa79
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (1245874081 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1245874081 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G007082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1245874081 : Int) * (8532938535866868665282358211035165012077671450487761259505817055070359444978212901210025456502724084154587733247643653 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (10630966956602620536706354641686240268105622818996376560934212337639910463851901063317384253606936842342663654093781181596857893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanH0) = N3.frac (10630966956602620536706354641686240268105622818996376560934212337639910463851901063317384253606936842342663654093781181596857893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1245874081 : Int) * (13985880430987957150226491717098762643226963449859926015513658689500465108201603222706214070020049081721791361 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (17424645928933005036605809309894532894367523962514824903306071262729056315753237977815742787475498301265030709559614241 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanP6) = N3.frac (17424645928933005036605809309894532894367523962514824903306071262729056315753237977815742787475498301265030709559614241) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17424645928933005036605809309894532894367523962514824903306071262729056315753237977815742787475498301265030709559614241 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (17424645928933005036605809309894532894367523962514824903306071262729056315753237977815742787475498301265030709559614241 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanP6) / (13 : Rat)) = N3.frac (17424645928933005036605809309894532894367523962514824903306071262729056315753237977815742787475498301265030709559614241) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((10630966956602620536706354641686240268105622818996376560934212337639910463851901063317384253606936842342663654093781181596857893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (17424645928933005036605809309894532894367523962514824903306071262729056315753237977815742787475498301265030709559614241 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanH0) - ((q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanP6) / (13 : Rat))) = N3.frac (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((10630966956602620536706354641686240268105622818996376560934212337639910463851901063317384253606936842342663654093781181596857893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (17424645928933005036605809309894532894367523962514824903306071262729056315753237977815742787475498301265030709559614241 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (10442290983561826136108762030529554333534537245343529227247722573247362423787948553559148903941072519930974925122880059276822467967362831911690958270889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanH0) + ((q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanP6) / (13 : Rat))) = N3.frac (10442290983561826136108762030529554333534537245343529227247722573247362423787948553559148903941072519930974925122880059276822467967362831911690958270889) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((4983496325 : Int) * 274877906944 - (1245874081 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS000G007082F00AtanUp - q11EdgeS000G007082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((10442290983561826136108762030529554333534537245343529227247722573247362423787948553559148903941072519930974925122880059276822467967362831911690958270889 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanH0) + ((q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G007082F00AtanUp - q11EdgeS000G007082F00AtanDown)) = N3.frac (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G007082F00AtanSeries.lo = N3.frac (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5fc159ab33b165e5
  have hBridge52 : q11EdgeS000G007082F00AtanSeries.hi = N3.frac (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce9e1210463511db
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanH0) - ((q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanP6) / (13 : Rat))) = q11EdgeS000G007082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanH0) + ((q11EdgeS000G007082F00AtanDown * q11EdgeS000G007082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G007082F00AtanUp - q11EdgeS000G007082F00AtanDown)) = q11EdgeS000G007082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_643af5db1e73935f : q11EdgeS000G007082F00AtanShifted.lo = N3.frac (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d47632ab4f46f37 : q11EdgeS000G007082F00AtanShifted.hi = N3.frac (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F00AtanShifted_exact : atanS q11EdgeS000G007082F00AtanReduced = q11EdgeS000G007082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G007082F00AtanReduced q11EdgeS000G007082F00AtanRatio q11EdgeS000G007082F00AtanIndex q11EdgeS000G007082F00AtanSeries q11EdgeS000G007082F00AtanShifted
    q11EdgeS000G007082F00AtanIndex_exact q11EdgeS000G007082F00AtanRatio_exact q11EdgeS000G007082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F00AtanSeries.lo = N3.frac (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5fc159ab33b165e5
  have hBridge5 : q11EdgeS000G007082F00AtanSeries.hi = N3.frac (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_ce9e1210463511db
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G007082F00AtanSeries.lo) = N3.frac (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G007082F00AtanSeries.hi) = N3.frac (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G007082F00AtanShifted.lo = N3.frac (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_643af5db1e73935f
  have hBridge17 : q11EdgeS000G007082F00AtanShifted.hi = N3.frac (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d47632ab4f46f37
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G007082F00AtanSeries.lo) = q11EdgeS000G007082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G007082F00AtanSeries.hi) = q11EdgeS000G007082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G007082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1d9ee2dab8689b40 : q11EdgeS000G007082F00AtanPositive.lo = N3.frac (68827099550224217040074735009781114958618262661352588078247451982111449536364704194557555729274133996841060341437489602738060375377173401701072173955887146423712133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5a27297fdc41d3bd : q11EdgeS000G007082F00AtanPositive.hi = N3.frac (68827099550264183410333387526384362525816034904563162069301929071571737378288452831560027596404651788256148471660223371489043564524238263440741400471487016405250166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS000G007082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G007082F00AtanPositive_exact : atanP q11EdgeS000G007082F00AtanMagnitude = q11EdgeS000G007082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G007082F00AtanMagnitude q11EdgeS000G007082F00AtanReduced q11EdgeS000G007082F00AtanShifted q11EdgeS000G007082F00AtanPositive
    q11EdgeS000G007082F00AtanReduced_exact q11EdgeS000G007082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F00AtanMagnitude = N3.frac (4844019292142027062223) (21955340650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt7 : (1 : Int) * 21955340650000000000 < (4844019292142027062223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4822063951492027062222 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G007082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G007082F00AtanShifted.lo = N3.frac (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_643af5db1e73935f
  have hBridge24 : q11EdgeS000G007082F00AtanShifted.hi = N3.frac (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d47632ab4f46f37
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (10442290985657214957606081223156388952818707757340954833145978062871664889201829944475501509139682176212669633006691117565095107008391064254791577760169 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68827099550224217040074735009781114958618262661352588078247451982111449536364704194557555729274133996841060341437489602738060375377173401701072173955887146423712133563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082F00AtanShifted.hi) = N3.frac (68827099550224217040074735009781114958618262661352588078247451982111449536364704194557555729274133996841060341437489602738060375377173401701072173955887146423712133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (10442290983561826136108762030408801537247031520439850968730153460289395482727720816979237830090360159662804985936616961759617264739596169094442831580759 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (68827099550264183410333387526384362525816034904563162069301929071571737378288452831560027596404651788256148471660223371489043564524238263440741400471487016405250166341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082F00AtanShifted.lo) = N3.frac (68827099550264183410333387526384362525816034904563162069301929071571737378288452831560027596404651788256148471660223371489043564524238263440741400471487016405250166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G007082F00AtanPositive.lo = N3.frac (68827099550224217040074735009781114958618262661352588078247451982111449536364704194557555729274133996841060341437489602738060375377173401701072173955887146423712133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d9ee2dab8689b40
  have hBridge46 : q11EdgeS000G007082F00AtanPositive.hi = N3.frac (68827099550264183410333387526384362525816034904563162069301929071571737378288452831560027596404651788256148471660223371489043564524238263440741400471487016405250166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5a27297fdc41d3bd
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (68827099550224217040074735009781114958618262661352588078247451982111449536364704194557555729274133996841060341437489602738060375377173401701072173955887146423712133563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68827099550224217040074735009781114958618262661352588078247451982111449536364704194557555729274133996841060341437489602738060375377173401701072173955887146423712133563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G007082F00AtanShifted.hi) = q11EdgeS000G007082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (68827099550264183410333387526384362525816034904563162069301929071571737378288452831560027596404651788256148471660223371489043564524238263440741400471487016405250166341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (68827099550264183410333387526384362525816034904563162069301929071571737378288452831560027596404651788256148471660223371489043564524238263440741400471487016405250166341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G007082F00AtanShifted.lo) = q11EdgeS000G007082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G007082F00AtanValue_exact : atanI q11EdgeS000G007082F00AtanArgument = q11EdgeS000G007082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G007082F00AtanArgument q11EdgeS000G007082F00AtanMagnitude q11EdgeS000G007082F00AtanPositive q11EdgeS000G007082F00AtanValue
    q11EdgeS000G007082F00AtanMagnitude_exact q11EdgeS000G007082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F00AtanArgument = N3.frac (4844019292142027062223) (21955340650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21955340650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21955340649999999999 rfl
  have hInt7 : (0 : Int) * 21955340650000000000 ≤ (4844019292142027062223 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4844019292142027062223 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G007082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G007082F00AtanPositive.lo = N3.frac (68827099550224217040074735009781114958618262661352588078247451982111449536364704194557555729274133996841060341437489602738060375377173401701072173955887146423712133563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d9ee2dab8689b40
  have hBridge10 : q11EdgeS000G007082F00AtanPositive.hi = N3.frac (68827099550264183410333387526384362525816034904563162069301929071571737378288452831560027596404651788256148471660223371489043564524238263440741400471487016405250166341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5a27297fdc41d3bd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1722125363979 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (68827099550224217040074735009781114958618262661352588078247451982111449536364704194557555729274133996841060341437489602738060375377173401701072173955887146423712133563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4126271874065446174396714282958172738336336672105835053338407546635707059716980161592875794340455808786008235113755082439828349040128536153602600091384978296052645888 rfl
  have hInt13 : (68827099550224217040074735009781114958618262661352588078247451982111449536364704194557555729274133996841060341437489602738060375377173401701072173955887146423712133563 : Int) * 1099511627776 < ((1722125363979 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39817216703742013220160800472052194837427914370501547912427444092840814807513126825381870584564230391493493049999920332661876046107852967478222705508615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS000G007082F00AtanPositive.lo) = N3.frac (1722125363979) 1099511627776 := root129_rdn_cert (1722125363979 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1722125363981 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (68827099550264183410333387526384362525816034904563162069301929071571737378288452831560027596404651788256148471660223371489043564524238263440741400471487016405250166341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4126272115647329458634798505482307215941258869095419412552414290242224334936061138939736499967758156200774470076768366839107137928241430503850994986226466087675887615 rfl
  have hInt17 : (68827099550264183410333387526384362525816034904563162069301929071571737378288452831560027596404651788256148471660223371489043564524238263440741400471487016405250166341 : Int) * 1099511627776 ≤ (1722125363981 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 39817216462160129935922716249528060359822992173511963553213437349234297532294045848035009878936928044078726815036907048262597257219740073127974310613773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS000G007082F00AtanPositive.hi) = N3.frac (1722125363981) 1099511627776 := root129_rup_cert (1722125363981 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G007082F00AtanValue.lo = N3.frac (1722125363979) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G007082F00AtanValue.hi = N3.frac (1722125363981) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1722125363979 : Int) * 1099511627776 = (1722125363979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G007082F00AtanPositive.lo) = q11EdgeS000G007082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1722125363981 : Int) * 1099511627776 = (1722125363981 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G007082F00AtanPositive.hi) = q11EdgeS000G007082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G007082F00 : EV := ⟨⟨((14778396225 : Rat) / 68719476736), ((59113584901 : Rat) / 274877906944)⟩, ⟨((2346129919013 : Rat) / 2199023255552), ((2346129919015 : Rat) / 2199023255552)⟩, ⟨((1722125363979 : Rat) / 1099511627776), ((1722125363981 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G007082F00AtU_exact : edge q11EdgeS000G007082F00U q11EdgeS000G007082Y = q11EdgeS000G007082F00 := by
  refine q11Edge082_exact q11EdgeS000G007082F00U q11EdgeS000G007082Y q11EdgeS000G007082F00LogArgument q11EdgeS000G007082F00AtanArgument q11EdgeS000G007082F00LogValue q11EdgeS000G007082F00AtanValue q11EdgeS000G007082F00
    q11EdgeS000G007082F00LogArgument_exact q11EdgeS000G007082F00AtanArgument_exact q11EdgeS000G007082F00LogValue_exact q11EdgeS000G007082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G007082F00U = N3.frac (14532057876426081186669) (5000165455763525405000) := rfl
  have hBridge5 : q11EdgeS000G007082Y = N3.frac (13173204390000000) (1000033091152705081) := rfl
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
  have hInt17 : 0 < (5000165455763525405000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000165455763525404999 rfl
  have hInt18 : (0 : Int) * 5000165455763525405000 ≤ (14532057876426081186669 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14532057876426081186669 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G007082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000033091152705081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000033091152705080 rfl
  have hInt22 : (0 : Int) * 1000033091152705081 ≤ (13173204390000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13173204390000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G007082F00LogValue.lo = N3.frac (2346129919013) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G007082F00LogValue.hi = N3.frac (2346129919015) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2346129919013 : Int) * (2199023255552 : Int) = (2346129919013 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F00LogValue.lo) = N3.frac (2346129919013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2346129919015 : Int) * (2199023255552 : Int) = (2346129919015 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F00LogValue.hi) = N3.frac (2346129919015) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G007082F00AtanValue.lo = N3.frac (1722125363979) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G007082F00AtanValue.hi = N3.frac (1722125363981) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2346129919013 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147106663461 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F00LogValue.lo) - (1 : Rat)) = N3.frac (147106663461) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (14532057876426081186669 : Int) * (147106663461 : Int) * (10995480118831757477959759298560000 : Int) = (2137762547423185850570380102601409 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F00LogValue.lo) - (1 : Rat))) = N3.frac (2137762547423185850570380102601409) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (13173204390000000 : Int) * (1722125363979 : Int) * (8590218842837310529656061952 : Int) = (177233667225769614592265625 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G007082Y * q11EdgeS000G007082F00AtanValue.lo) = N3.frac (177233667225769614592265625) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((2137762547423185850570380102601409 : Int) * 8590218842837310529656061952 + (177233667225769614592265625 : Int) * 10995480118831757477959759298560000) * (10995480118831757477959759298560000 : Int) = (2364621641472170957248480102601409 : Int) * 10995480118831757477959759298560000 * 8590218842837310529656061952 := rfl
  have hBridge57 : ((q11EdgeS000G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F00AtanValue.lo)) = N3.frac (2364621641472170957248480102601409) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2346129919015 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (147106663463 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F00LogValue.hi) - (1 : Rat)) = N3.frac (147106663463) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000165455763525405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (14532057876426081186669 : Int) * (147106663463 : Int) * (10995480118831757477959759298560000 : Int) = (2137762547452249966323232264974747 : Int) * 5000165455763525405000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F00LogValue.hi) - (1 : Rat))) = N3.frac (2137762547452249966323232264974747) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000033091152705081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (13173204390000000 : Int) * (1722125363981 : Int) * (8590218842837310529656061952 : Int) = (177233667225975445910859375 : Int) * 1000033091152705081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G007082Y * q11EdgeS000G007082F00AtanValue.hi) = N3.frac (177233667225975445910859375) (8590218842837310529656061952) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8590218842837310529656061952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (10995480118831757477959759298560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((2137762547452249966323232264974747 : Int) * 8590218842837310529656061952 + (177233667225975445910859375 : Int) * 10995480118831757477959759298560000) * (10995480118831757477959759298560000 : Int) = (2364621641501498537089132264974747 : Int) * 10995480118831757477959759298560000 * 8590218842837310529656061952 := rfl
  have hBridge77 : ((q11EdgeS000G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F00AtanValue.hi)) = N3.frac (2364621641501498537089132264974747) (10995480118831757477959759298560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10995480118831757477959759298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (236454339600 : Int) * 10995480118831757477959759298560000 ≤ (2364621641472170957248480102601409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6131020250492023397258670725136384 rfl
  have hInt80 : (2364621641472170957248480102601409 : Int) * 1099511627776 < ((236454339600 : Int)+1) * 10995480118831757477959759298560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4864459868339734080701088573423615 rfl
  have hBridge81 : (rdn ((q11EdgeS000G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F00AtanValue.lo))) = N3.frac (236454339600) 1099511627776 := root129_rdn_cert (236454339600 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (10995480118831757477959759298560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((236454339604 : Int)-1) * 10995480118831757477959759298560000 < (2364621641501498537089132264974747 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5390594943322812711902516632092671 rfl
  have hInt84 : (2364621641501498537089132264974747 : Int) * 1099511627776 ≤ (236454339604 : Int) * 10995480118831757477959759298560000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5604885175508944766057242666467328 rfl
  have hBridge85 : (rup ((q11EdgeS000G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F00AtanValue.hi))) = N3.frac (236454339604) 1099511627776 := root129_rup_cert (236454339604 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G007082F00.g.lo = N3.frac (14778396225) (68719476736) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (236454339600 : Int) * 68719476736 = (14778396225 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F00AtanValue.lo))) = q11EdgeS000G007082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G007082F00.g.hi = N3.frac (59113584901) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (236454339604 : Int) * 274877906944 = (59113584901 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G007082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G007082Y * q11EdgeS000G007082F00AtanValue.hi))) = q11EdgeS000G007082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G007082F00.l.lo = N3.frac (2346129919013) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2346129919013 : Int) * 2199023255552 = (2346129919013 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F00LogValue.lo) = q11EdgeS000G007082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G007082F00.l.hi = N3.frac (2346129919015) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2346129919015 : Int) * 2199023255552 = (2346129919015 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G007082F00LogValue.hi) = q11EdgeS000G007082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G007082F00.a.lo = N3.frac (1722125363979) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1722125363979 : Int) * 1099511627776 = (1722125363979 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G007082F00AtanValue.lo = q11EdgeS000G007082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G007082F00.a.hi = N3.frac (1722125363981) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1722125363981 : Int) * 1099511627776 = (1722125363981 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G007082F00AtanValue.hi = q11EdgeS000G007082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G007082F00_exact : edge (q11EdgeS000G007082X + frequencyEdge 0) q11EdgeS000G007082Y = q11EdgeS000G007082F00 := by
  rw [q11EdgeS000G007082F00U_exact]
  exact q11EdgeS000G007082F00AtU_exact

end Li2Lean.P0.Q11Data
end
