/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G015.Coordinates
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
def q11EdgeS000G015082P07U : Rat := ((800762347074801560963 : Rat) / 625088341377978700625)
def q11EdgeS000G015082P07LogArgument : Rat := ((641509880880406271004812756344501405487369 : Rat) / 390735434526672438956901724376163375390625)
def q11EdgeS000G015082P07AtanArgument : Rat := ((800762347074801560963 : Rat) / 17016003868750000000)
theorem q11EdgeS000G015082P07U_exact : q11EdgeS000G015082X - pinnedEdge 7 = q11EdgeS000G015082P07U := by
  have hBridge1 : q11EdgeS000G015082X = N3.frac (12031893849000220793329) (5000706731023829605000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000706731023829605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625088341377978700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031893849000220793329 : Int) * 32 - (36 : Int) * 5000706731023829605000) * (625088341377978700625 : Int) = (800762347074801560963 : Int) * 5000706731023829605000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G015082X - pinnedEdge 7) = N3.frac (800762347074801560963) (625088341377978700625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G015082P07U = N3.frac (800762347074801560963) (625088341377978700625) := rfl
  have hInt9 : (625088341377978700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625088341377978700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (800762347074801560963 : Int) * 625088341377978700625 = (800762347074801560963 : Int) * 625088341377978700625 := rfl
  have hBridge12 : (q11EdgeS000G015082X - pinnedEdge 7) = q11EdgeS000G015082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G015082P07LogArgument_exact : q11EdgeS000G015082P07U ^ 2 + q11EdgeS000G015082Y ^ 2 = q11EdgeS000G015082P07LogArgument := by
  have hBridge1 : q11EdgeS000G015082P07U = N3.frac (800762347074801560963) (625088341377978700625) := rfl
  have hInt2 : (625088341377978700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625088341377978700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (390735434526672438956901724376163375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (800762347074801560963 : Int) * (800762347074801560963 : Int) * (390735434526672438956901724376163375390625 : Int) = (641220336492744956037586193844501405487369 : Int) * 625088341377978700625 * 625088341377978700625 := rfl
  have hBridge6 : (q11EdgeS000G015082P07U * q11EdgeS000G015082P07U) = N3.frac (641220336492744956037586193844501405487369) (390735434526672438956901724376163375390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07U ^ 2) = (q11EdgeS000G015082P07U * q11EdgeS000G015082P07U) := pow_two q11EdgeS000G015082P07U
  have hBridge8 : (q11EdgeS000G015082P07U ^ 2) = N3.frac (641220336492744956037586193844501405487369) (390735434526672438956901724376163375390625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt10 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27225606190000000 : Int) * (27225606190000000 : Int) * (1000282712388281443729668414402978241 : Int) = (741233632412966316100000000000000 : Int) * 1000141346204765921 * 1000141346204765921 := rfl
  have hBridge14 : (q11EdgeS000G015082Y * q11EdgeS000G015082Y) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G015082Y ^ 2) = (q11EdgeS000G015082Y * q11EdgeS000G015082Y) := pow_two q11EdgeS000G015082Y
  have hBridge16 : (q11EdgeS000G015082Y ^ 2) = N3.frac (741233632412966316100000000000000) (1000282712388281443729668414402978241) := hBridge15.trans hBridge14
  have hInt17 : (390735434526672438956901724376163375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000282712388281443729668414402978241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390735434526672438956901724376163375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((641220336492744956037586193844501405487369 : Int) * 1000282712388281443729668414402978241 + (741233632412966316100000000000000 : Int) * 390735434526672438956901724376163375390625) * (390735434526672438956901724376163375390625 : Int) = (641509880880406271004812756344501405487369 : Int) * 390735434526672438956901724376163375390625 * 1000282712388281443729668414402978241 := rfl
  have hBridge21 : ((q11EdgeS000G015082P07U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = N3.frac (641509880880406271004812756344501405487369) (390735434526672438956901724376163375390625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G015082P07LogArgument = N3.frac (641509880880406271004812756344501405487369) (390735434526672438956901724376163375390625) := rfl
  have hInt23 : (390735434526672438956901724376163375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (390735434526672438956901724376163375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (641509880880406271004812756344501405487369 : Int) * 390735434526672438956901724376163375390625 = (641509880880406271004812756344501405487369 : Int) * 390735434526672438956901724376163375390625 := rfl
  have hBridge26 : ((q11EdgeS000G015082P07U ^ 2) + (q11EdgeS000G015082Y ^ 2)) = q11EdgeS000G015082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G015082P07AtanArgument_exact : q11EdgeS000G015082P07U / q11EdgeS000G015082Y = q11EdgeS000G015082P07AtanArgument := by
  have hBridge1 : q11EdgeS000G015082P07U = N3.frac (800762347074801560963) (625088341377978700625) := rfl
  have hBridge2 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
  have hInt3 : (625088341377978700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (17016003868750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (27225606190000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (800762347074801560963 : Int) * 1000141346204765921 * (17016003868750000000 : Int) = (800762347074801560963 : Int) * 625088341377978700625 * (27225606190000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G015082P07U / q11EdgeS000G015082Y) = N3.frac (800762347074801560963) (17016003868750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G015082P07AtanArgument = N3.frac (800762347074801560963) (17016003868750000000) := rfl
  have hInt10 : (17016003868750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17016003868750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (800762347074801560963 : Int) * 17016003868750000000 = (800762347074801560963 : Int) * 17016003868750000000 := rfl
  have hBridge13 : (q11EdgeS000G015082P07U / q11EdgeS000G015082Y) = q11EdgeS000G015082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G015082P07LogK : Int := 1
def q11EdgeS000G015082P07LogDown : Rat := ((451294860303 : Rat) / 549755813888)
def q11EdgeS000G015082P07LogUp : Rat := ((902589720607 : Rat) / 1099511627776)
def q11EdgeS000G015082P07LogY : Rat := ((-98460953585 : Rat) / 1001050674191)
theorem q11EdgeS000G015082P07LogK_exact : logRed q11EdgeS000G015082P07LogArgument = q11EdgeS000G015082P07LogK := by
  have hBridge1 : q11EdgeS000G015082P07LogArgument = N3.frac (641509880880406271004812756344501405487369) (390735434526672438956901724376163375390625) := rfl
  have hInt2 : (390735434526672438956901724376163375390625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (88654003604768099491740142406914886882729 : Int) * 641509880880406271004812756344501405487369 + (-145552243965177563935256873121100326598128 : Int) * 390735434526672438956901724376163375390625 = 1 := rfl
  have hBridge4 : q11EdgeS000G015082P07LogArgument.num = (641509880880406271004812756344501405487369 : Int) ∧ q11EdgeS000G015082P07LogArgument.den = (390735434526672438956901724376163375390625 : Nat) := N3.canonical hInt2 (88654003604768099491740142406914886882729) (-145552243965177563935256873121100326598128) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 641509880880406271004812756344501405487369 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (641509880880406271004812756344501405487369 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 641509880880406271004812756344501405487369 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 390735434526672438956901724376163375390625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (390735434526672438956901724376163375390625 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 390735434526672438956901724376163375390625 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (390735434526672438956901724376163375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (390735434526672438956901724376163375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (641509880880406271004812756344501405487369 : Int) * 1 * (390735434526672438956901724376163375390625 : Int) = (641509880880406271004812756344501405487369 : Int) * 390735434526672438956901724376163375390625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS000G015082P07LogArgument / pow2z (0 : Int)) = N3.frac (641509880880406271004812756344501405487369) (390735434526672438956901724376163375390625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (390735434526672438956901724376163375390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390735434526672438956901724376163375390624 rfl
  have hInt41 : (4 : Int) * 390735434526672438956901724376163375390625 < (641509880880406271004812756344501405487369 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 361587904534529057186831371528850714899606 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS000G015082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (138 : Int) - 138 = 0 := rfl
  have he : (Nat.log2 q11EdgeS000G015082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G015082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 641509880880406271004812756344501405487369 : Int) - (Nat.log2 390735434526672438956901724376163375390625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS000G015082P07LogArgument (0) he hBridge42
theorem q11EdgeS000G015082P07LogDown_exact : rdn (q11EdgeS000G015082P07LogArgument / pow2z q11EdgeS000G015082P07LogK) = q11EdgeS000G015082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G015082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P07LogArgument = N3.frac (641509880880406271004812756344501405487369) (390735434526672438956901724376163375390625) := rfl
  have hInt10 : (390735434526672438956901724376163375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781470869053344877913803448752326750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641509880880406271004812756344501405487369 : Int) * 1 * (781470869053344877913803448752326750781250 : Int) = (641509880880406271004812756344501405487369 : Int) * 390735434526672438956901724376163375390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P07LogArgument / pow2z q11EdgeS000G015082P07LogK) = N3.frac (641509880880406271004812756344501405487369) (781470869053344877913803448752326750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781470869053344877913803448752326750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (902589720606 : Int) * 781470869053344877913803448752326750781250 ≤ (641509880880406271004812756344501405487369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616793950718829898270170494468678074123844 rfl
  have hInt18 : (641509880880406271004812756344501405487369 : Int) * 1099511627776 < ((902589720606 : Int)+1) * 781470869053344877913803448752326750781250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 164676918334514979643632954283648676657405 rfl
  have hBridge19 : (rdn (q11EdgeS000G015082P07LogArgument / pow2z q11EdgeS000G015082P07LogK)) = N3.frac (902589720606) 1099511627776 := root129_rdn_cert (902589720606 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P07LogDown = N3.frac (451294860303) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902589720606 : Int) * 549755813888 = (451294860303 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G015082P07LogArgument / pow2z q11EdgeS000G015082P07LogK)) = q11EdgeS000G015082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P07LogUp_exact : rup (q11EdgeS000G015082P07LogArgument / pow2z q11EdgeS000G015082P07LogK) = q11EdgeS000G015082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G015082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G015082P07LogK]
  have hBridge8 : pow2z q11EdgeS000G015082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P07LogArgument = N3.frac (641509880880406271004812756344501405487369) (390735434526672438956901724376163375390625) := rfl
  have hInt10 : (390735434526672438956901724376163375390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (781470869053344877913803448752326750781250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (641509880880406271004812756344501405487369 : Int) * 1 * (781470869053344877913803448752326750781250 : Int) = (641509880880406271004812756344501405487369 : Int) * 390735434526672438956901724376163375390625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P07LogArgument / pow2z q11EdgeS000G015082P07LogK) = N3.frac (641509880880406271004812756344501405487369) (781470869053344877913803448752326750781250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (781470869053344877913803448752326750781250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((902589720607 : Int)-1) * 781470869053344877913803448752326750781250 < (641509880880406271004812756344501405487369 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 616793950718829898270170494468678074123843 rfl
  have hInt18 : (641509880880406271004812756344501405487369 : Int) * 1099511627776 ≤ (902589720607 : Int) * 781470869053344877913803448752326750781250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 164676918334514979643632954283648676657406 rfl
  have hBridge19 : (rup (q11EdgeS000G015082P07LogArgument / pow2z q11EdgeS000G015082P07LogK)) = N3.frac (902589720607) 1099511627776 := root129_rup_cert (902589720607 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G015082P07LogUp = N3.frac (902589720607) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (902589720607 : Int) * 1099511627776 = (902589720607 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G015082P07LogArgument / pow2z q11EdgeS000G015082P07LogK)) = q11EdgeS000G015082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G015082P07LogY_exact : logCoordinate q11EdgeS000G015082P07LogDown = q11EdgeS000G015082P07LogY := by
  have hBridge1 : q11EdgeS000G015082P07LogDown = N3.frac (451294860303) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((451294860303 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-98460953585 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G015082P07LogDown - (1 : Rat)) = N3.frac (-98460953585) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((451294860303 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1001050674191 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G015082P07LogDown + (1 : Rat)) = N3.frac (1001050674191) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-98460953585 : Int) * 549755813888 * (1001050674191 : Int) = (-98460953585 : Int) * 549755813888 * (1001050674191 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G015082P07LogDown - (1 : Rat)) / (q11EdgeS000G015082P07LogDown + (1 : Rat))) = N3.frac (-98460953585) (1001050674191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G015082P07LogDown = ((q11EdgeS000G015082P07LogDown - (1 : Rat)) / (q11EdgeS000G015082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G015082P07LogDown = N3.frac (-98460953585) (1001050674191) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hInt23 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-98460953585 : Int) * 1001050674191 = (-98460953585 : Int) * 1001050674191 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G015082P07LogDown = q11EdgeS000G015082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G015082P07LogH0 : Rat := ((702587230240404223830561663808653414686911329311774140516792249321560478164095090077568217988728188306510756431044725647868 : Rat) / 700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893)
def q11EdgeS000G015082P07LogH1 : Rat := ((234310374291231483400330385665396139708571700156896661657725840903626469665541007072812067181226311 : Rat) / 698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453)
def q11EdgeS000G015082P07LogH2 : Rat := ((702235748323936559083604316035906471317362889202541322378492912884700341088 : Rat) / 3486900972919684420829274285928428254087733640041737609709743457876944161065)
def q11EdgeS000G015082P07LogH3 : Rat := ((100170694700828627707846086205640347264310901403439 : Rat) / 695917062157209151231154916720744419441550825997173)
def q11EdgeS000G015082P07LogH4 : Rat := ((11110378009708619687719316 : Rat) / 99208142777527307716943619)
def q11EdgeS000G015082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P07LogP1 : Rat := ((9694559380867524352225 : Rat) / 1002102452298255633504481)
def q11EdgeS000G015082P07LogP2 : Rat := ((93984481589166517093235193742703405862450625 : Rat) / 1004209324902177707404263949091983289237447079361)
def q11EdgeS000G015082P07LogP3 : Rat := ((911138137646225391177997703363410861242978841871736245904171390625 : Rat) / 1006320627105248029099357658276602670732390660906706380868612830556116641)
def q11EdgeS000G015082P07LogP4 : Rat := ((8833082779584380010287861453458252000939879701775521957740430029375307407577330562890625 : Rat) / 1008436368220487508174536005807675599801436186570329549618248045914928360880518712155069032168321)
def q11EdgeS000G015082P07LogP5 : Rat := ((85632845522799138146729425476917346217307396632115668279260685415264092354439044364000756260978884076650390625 : Rat) / 1010556557580497236429632148177586628486447976706950730518570098432740194649042095357757401652661219597853322819499746401)
def q11EdgeS000G015082P07LogP6 : Rat := ((830172705873431967417641381868789764094914072830293014508652429013016308228699809024346973002094361791939502867257309874746337890625 : Rat) / 1012681204537499654278636835577624314491795718264812665635622934541058060582430359716266978548598361082845798662614182244448159007473778397122881)
theorem q11EdgeS000G015082P07LogH6_exact : hsum (q11EdgeS000G015082P07LogY ^ 2) 6 0 = q11EdgeS000G015082P07LogH6 := by
  have hBridge1 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hInt2 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98460953585 : Int) * (-98460953585 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1001050674191 * 1001050674191 := rfl
  have hBridge6 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07LogY ^ 2) = (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) := pow_two q11EdgeS000G015082P07LogY
  have hBridge8 : (q11EdgeS000G015082P07LogY ^ 2) = N3.frac (9694559380867524352225) (1002102452298255633504481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G015082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G015082P07LogH5_exact : hsum (q11EdgeS000G015082P07LogY ^ 2) 5 1 = q11EdgeS000G015082P07LogH5 := by
  have hBridge1 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hInt2 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98460953585 : Int) * (-98460953585 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1001050674191 * 1001050674191 := rfl
  have hBridge6 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07LogY ^ 2) = (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) := pow_two q11EdgeS000G015082P07LogY
  have hBridge8 : (q11EdgeS000G015082P07LogY ^ 2) = N3.frac (9694559380867524352225) (1002102452298255633504481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9694559380867524352225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1002102452298255633504481 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH6)) = q11EdgeS000G015082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P07LogY ^ 2) 5 0 q11EdgeS000G015082P07LogH6 q11EdgeS000G015082P07LogH5 q11EdgeS000G015082P07LogH6_exact hBridge32
theorem q11EdgeS000G015082P07LogH4_exact : hsum (q11EdgeS000G015082P07LogY ^ 2) 4 2 = q11EdgeS000G015082P07LogH4 := by
  have hBridge1 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hInt2 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98460953585 : Int) * (-98460953585 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1001050674191 * 1001050674191 := rfl
  have hBridge6 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07LogY ^ 2) = (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) := pow_two q11EdgeS000G015082P07LogY
  have hBridge8 : (q11EdgeS000G015082P07LogY ^ 2) = N3.frac (9694559380867524352225) (1002102452298255633504481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P07LogH4 = N3.frac (11110378009708619687719316) (99208142777527307716943619) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11023126975280811968549291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9694559380867524352225 : Int) * (1 : Int) * (11023126975280811968549291 : Int) = (9694559380867524352225 : Int) * 1002102452298255633504481 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH5) = N3.frac (9694559380867524352225) (11023126975280811968549291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11023126975280811968549291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99208142777527307716943619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11023126975280811968549291 + (9694559380867524352225 : Int) * 9) * (99208142777527307716943619 : Int) = (11110378009708619687719316 : Int) * 9 * 11023126975280811968549291 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH5)) = N3.frac (11110378009708619687719316) (99208142777527307716943619) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99208142777527307716943619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99208142777527307716943619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11110378009708619687719316 : Int) * 99208142777527307716943619 = (11110378009708619687719316 : Int) * 99208142777527307716943619 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH5)) = q11EdgeS000G015082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P07LogY ^ 2) 4 1 q11EdgeS000G015082P07LogH5 q11EdgeS000G015082P07LogH4 q11EdgeS000G015082P07LogH5_exact hBridge32
theorem q11EdgeS000G015082P07LogH3_exact : hsum (q11EdgeS000G015082P07LogY ^ 2) 3 3 = q11EdgeS000G015082P07LogH3 := by
  have hBridge1 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hInt2 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98460953585 : Int) * (-98460953585 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1001050674191 * 1001050674191 := rfl
  have hBridge6 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07LogY ^ 2) = (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) := pow_two q11EdgeS000G015082P07LogY
  have hBridge8 : (q11EdgeS000G015082P07LogY ^ 2) = N3.frac (9694559380867524352225) (1002102452298255633504481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P07LogH3 = N3.frac (100170694700828627707846086205640347264310901403439) (695917062157209151231154916720744419441550825997173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P07LogH4 = N3.frac (11110378009708619687719316) (99208142777527307716943619) := rfl
  have hInt19 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99208142777527307716943619 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (99416723165315593033022130960106345634507260856739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9694559380867524352225 : Int) * (11110378009708619687719316 : Int) * (99416723165315593033022130960106345634507260856739 : Int) = (107710219359004953546279320790571661400520078100 : Int) * 1002102452298255633504481 * 99208142777527307716943619 := rfl
  have hBridge23 : ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH4) = N3.frac (107710219359004953546279320790571661400520078100) (99416723165315593033022130960106345634507260856739) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (99416723165315593033022130960106345634507260856739 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (695917062157209151231154916720744419441550825997173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 99416723165315593033022130960106345634507260856739 + (107710219359004953546279320790571661400520078100 : Int) * 7) * (695917062157209151231154916720744419441550825997173 : Int) = (100170694700828627707846086205640347264310901403439 : Int) * 7 * 99416723165315593033022130960106345634507260856739 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH4)) = N3.frac (100170694700828627707846086205640347264310901403439) (695917062157209151231154916720744419441550825997173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (695917062157209151231154916720744419441550825997173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (695917062157209151231154916720744419441550825997173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100170694700828627707846086205640347264310901403439 : Int) * 695917062157209151231154916720744419441550825997173 = (100170694700828627707846086205640347264310901403439 : Int) * 695917062157209151231154916720744419441550825997173 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH4)) = q11EdgeS000G015082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P07LogY ^ 2) 3 2 q11EdgeS000G015082P07LogH4 q11EdgeS000G015082P07LogH3 q11EdgeS000G015082P07LogH4_exact hBridge32
theorem q11EdgeS000G015082P07LogH2_exact : hsum (q11EdgeS000G015082P07LogY ^ 2) 2 4 = q11EdgeS000G015082P07LogH2 := by
  have hBridge1 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hInt2 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98460953585 : Int) * (-98460953585 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1001050674191 * 1001050674191 := rfl
  have hBridge6 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07LogY ^ 2) = (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) := pow_two q11EdgeS000G015082P07LogY
  have hBridge8 : (q11EdgeS000G015082P07LogY ^ 2) = N3.frac (9694559380867524352225) (1002102452298255633504481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P07LogH2 = N3.frac (702235748323936559083604316035906471317362889202541322378492912884700341088) (3486900972919684420829274285928428254087733640041737609709743457876944161065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P07LogH3 = N3.frac (100170694700828627707846086205640347264310901403439) (695917062157209151231154916720744419441550825997173) := rfl
  have hInt19 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (695917062157209151231154916720744419441550825997173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (697380194583936884165854857185685650817546728008347521941948691575388832213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9694559380867524352225 : Int) * (100170694700828627707846086205640347264310901403439 : Int) * (697380194583936884165854857185685650817546728008347521941948691575388832213 : Int) = (971110747999934983549891770044164099963232238838760087308844261862301775 : Int) * 1002102452298255633504481 * 695917062157209151231154916720744419441550825997173 := rfl
  have hBridge23 : ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH3) = N3.frac (971110747999934983549891770044164099963232238838760087308844261862301775) (697380194583936884165854857185685650817546728008347521941948691575388832213) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (697380194583936884165854857185685650817546728008347521941948691575388832213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3486900972919684420829274285928428254087733640041737609709743457876944161065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 697380194583936884165854857185685650817546728008347521941948691575388832213 + (971110747999934983549891770044164099963232238838760087308844261862301775 : Int) * 5) * (3486900972919684420829274285928428254087733640041737609709743457876944161065 : Int) = (702235748323936559083604316035906471317362889202541322378492912884700341088 : Int) * 5 * 697380194583936884165854857185685650817546728008347521941948691575388832213 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH3)) = N3.frac (702235748323936559083604316035906471317362889202541322378492912884700341088) (3486900972919684420829274285928428254087733640041737609709743457876944161065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3486900972919684420829274285928428254087733640041737609709743457876944161065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3486900972919684420829274285928428254087733640041737609709743457876944161065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (702235748323936559083604316035906471317362889202541322378492912884700341088 : Int) * 3486900972919684420829274285928428254087733640041737609709743457876944161065 = (702235748323936559083604316035906471317362889202541322378492912884700341088 : Int) * 3486900972919684420829274285928428254087733640041737609709743457876944161065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH3)) = q11EdgeS000G015082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P07LogY ^ 2) 2 3 q11EdgeS000G015082P07LogH3 q11EdgeS000G015082P07LogH2 q11EdgeS000G015082P07LogH3_exact hBridge32
theorem q11EdgeS000G015082P07LogH1_exact : hsum (q11EdgeS000G015082P07LogY ^ 2) 1 5 = q11EdgeS000G015082P07LogH1 := by
  have hBridge1 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hInt2 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98460953585 : Int) * (-98460953585 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1001050674191 * 1001050674191 := rfl
  have hBridge6 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07LogY ^ 2) = (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) := pow_two q11EdgeS000G015082P07LogY
  have hBridge8 : (q11EdgeS000G015082P07LogY ^ 2) = N3.frac (9694559380867524352225) (1002102452298255633504481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P07LogH1 = N3.frac (234310374291231483400330385665396139708571700156896661657725840903626469665541007072812067181226311) (698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P07LogH2 = N3.frac (702235748323936559083604316035906471317362889202541322378492912884700341088) (3486900972919684420829274285928428254087733640041737609709743457876944161065) := rfl
  have hInt19 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3486900972919684420829274285928428254087733640041737609709743457876944161065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9694559380867524352225 : Int) * (702235748323936559083604316035906471317362889202541322378492912884700341088 : Int) * (698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453 : Int) = (1361573232298869012012568323823076154439941059150535695910542297278018302141184564991120750344160 : Int) * 1002102452298255633504481 * 3486900972919684420829274285928428254087733640041737609709743457876944161065 := rfl
  have hBridge23 : ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH2) = N3.frac (1361573232298869012012568323823076154439941059150535695910542297278018302141184564991120750344160) (698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453 + (1361573232298869012012568323823076154439941059150535695910542297278018302141184564991120750344160 : Int) * 3) * (698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453 : Int) = (234310374291231483400330385665396139708571700156896661657725840903626469665541007072812067181226311 : Int) * 3 * 698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH2)) = N3.frac (234310374291231483400330385665396139708571700156896661657725840903626469665541007072812067181226311) (698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (234310374291231483400330385665396139708571700156896661657725840903626469665541007072812067181226311 : Int) * 698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453 = (234310374291231483400330385665396139708571700156896661657725840903626469665541007072812067181226311 : Int) * 698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH2)) = q11EdgeS000G015082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P07LogY ^ 2) 1 4 q11EdgeS000G015082P07LogH2 q11EdgeS000G015082P07LogH1 q11EdgeS000G015082P07LogH2_exact hBridge32
theorem q11EdgeS000G015082P07LogH0_exact : hsum (q11EdgeS000G015082P07LogY ^ 2) 0 6 = q11EdgeS000G015082P07LogH0 := by
  have hBridge1 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hInt2 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-98460953585 : Int) * (-98460953585 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1001050674191 * 1001050674191 := rfl
  have hBridge6 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07LogY ^ 2) = (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) := pow_two q11EdgeS000G015082P07LogY
  have hBridge8 : (q11EdgeS000G015082P07LogY ^ 2) = N3.frac (9694559380867524352225) (1002102452298255633504481) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G015082P07LogH0 = N3.frac (702587230240404223830561663808653414686911329311774140516792249321560478164095090077568217988728188306510756431044725647868) (700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G015082P07LogH1 = N3.frac (234310374291231483400330385665396139708571700156896661657725840903626469665541007072812067181226311) (698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453) := rfl
  have hInt19 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9694559380867524352225 : Int) * (234310374291231483400330385665396139708571700156896661657725840903626469665541007072812067181226311 : Int) * (700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893 : Int) = (2271535837119638984826585121585881145802881453857284267423171107671523272308917994642338643433963125198403717131401391975 : Int) * 1002102452298255633504481 * 698846403176797843164953452024719190662395277293238377885445895819045354090199467523462839292646453 := rfl
  have hBridge23 : ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH1) = N3.frac (2271535837119638984826585121585881145802881453857284267423171107671523272308917994642338643433963125198403717131401391975) (700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893 + (2271535837119638984826585121585881145802881453857284267423171107671523272308917994642338643433963125198403717131401391975 : Int) * 1) * (700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893 : Int) = (702587230240404223830561663808653414686911329311774140516792249321560478164095090077568217988728188306510756431044725647868 : Int) * 1 * 700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH1)) = N3.frac (702587230240404223830561663808653414686911329311774140516792249321560478164095090077568217988728188306510756431044725647868) (700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (702587230240404223830561663808653414686911329311774140516792249321560478164095090077568217988728188306510756431044725647868 : Int) * 700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893 = (702587230240404223830561663808653414686911329311774140516792249321560478164095090077568217988728188306510756431044725647868 : Int) * 700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G015082P07LogY ^ 2) * q11EdgeS000G015082P07LogH1)) = q11EdgeS000G015082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G015082P07LogY ^ 2) 0 5 q11EdgeS000G015082P07LogH1 q11EdgeS000G015082P07LogH0 q11EdgeS000G015082P07LogH1_exact hBridge32
theorem q11EdgeS000G015082P07LogP0_exact : (q11EdgeS000G015082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P07LogP0 := by
  have hBridge1 : q11EdgeS000G015082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G015082P07LogP1_exact : (q11EdgeS000G015082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P07LogP1 := by
  have hBridge1 : q11EdgeS000G015082P07LogP1 = N3.frac (9694559380867524352225) (1002102452298255633504481) := rfl
  have hBridge2 : q11EdgeS000G015082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hInt4 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98460953585 : Int) * (-98460953585 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1001050674191 * 1001050674191 := rfl
  have hBridge8 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P07LogY ^ 2) = (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) := pow_two q11EdgeS000G015082P07LogY
  have hBridge10 : (q11EdgeS000G015082P07LogY ^ 2) = N3.frac (9694559380867524352225) (1002102452298255633504481) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9694559380867524352225 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1 * 1002102452298255633504481 := rfl
  have hBridge15 : (q11EdgeS000G015082P07LogP0 * (q11EdgeS000G015082P07LogY ^ 2)) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9694559380867524352225 : Int) * 1002102452298255633504481 = (9694559380867524352225 : Int) * 1002102452298255633504481 := rfl
  have hBridge19 : (q11EdgeS000G015082P07LogP0 * (q11EdgeS000G015082P07LogY ^ 2)) = q11EdgeS000G015082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P07LogY ^ 2) 0 q11EdgeS000G015082P07LogP0 q11EdgeS000G015082P07LogP1 q11EdgeS000G015082P07LogP0_exact hBridge19
theorem q11EdgeS000G015082P07LogP2_exact : (q11EdgeS000G015082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P07LogP2 := by
  have hBridge1 : q11EdgeS000G015082P07LogP2 = N3.frac (93984481589166517093235193742703405862450625) (1004209324902177707404263949091983289237447079361) := rfl
  have hBridge2 : q11EdgeS000G015082P07LogP1 = N3.frac (9694559380867524352225) (1002102452298255633504481) := rfl
  have hBridge3 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hInt4 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98460953585 : Int) * (-98460953585 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1001050674191 * 1001050674191 := rfl
  have hBridge8 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P07LogY ^ 2) = (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) := pow_two q11EdgeS000G015082P07LogY
  have hBridge10 : (q11EdgeS000G015082P07LogY ^ 2) = N3.frac (9694559380867524352225) (1002102452298255633504481) := hBridge9.trans hBridge8
  have hInt11 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1004209324902177707404263949091983289237447079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9694559380867524352225 : Int) * (9694559380867524352225 : Int) * (1004209324902177707404263949091983289237447079361 : Int) = (93984481589166517093235193742703405862450625 : Int) * 1002102452298255633504481 * 1002102452298255633504481 := rfl
  have hBridge15 : (q11EdgeS000G015082P07LogP1 * (q11EdgeS000G015082P07LogY ^ 2)) = N3.frac (93984481589166517093235193742703405862450625) (1004209324902177707404263949091983289237447079361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1004209324902177707404263949091983289237447079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1004209324902177707404263949091983289237447079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93984481589166517093235193742703405862450625 : Int) * 1004209324902177707404263949091983289237447079361 = (93984481589166517093235193742703405862450625 : Int) * 1004209324902177707404263949091983289237447079361 := rfl
  have hBridge19 : (q11EdgeS000G015082P07LogP1 * (q11EdgeS000G015082P07LogY ^ 2)) = q11EdgeS000G015082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P07LogY ^ 2) 1 q11EdgeS000G015082P07LogP1 q11EdgeS000G015082P07LogP2 q11EdgeS000G015082P07LogP1_exact hBridge19
theorem q11EdgeS000G015082P07LogP3_exact : (q11EdgeS000G015082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P07LogP3 := by
  have hBridge1 : q11EdgeS000G015082P07LogP3 = N3.frac (911138137646225391177997703363410861242978841871736245904171390625) (1006320627105248029099357658276602670732390660906706380868612830556116641) := rfl
  have hBridge2 : q11EdgeS000G015082P07LogP2 = N3.frac (93984481589166517093235193742703405862450625) (1004209324902177707404263949091983289237447079361) := rfl
  have hBridge3 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hInt4 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98460953585 : Int) * (-98460953585 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1001050674191 * 1001050674191 := rfl
  have hBridge8 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P07LogY ^ 2) = (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) := pow_two q11EdgeS000G015082P07LogY
  have hBridge10 : (q11EdgeS000G015082P07LogY ^ 2) = N3.frac (9694559380867524352225) (1002102452298255633504481) := hBridge9.trans hBridge8
  have hInt11 : (1004209324902177707404263949091983289237447079361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1006320627105248029099357658276602670732390660906706380868612830556116641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (93984481589166517093235193742703405862450625 : Int) * (9694559380867524352225 : Int) * (1006320627105248029099357658276602670732390660906706380868612830556116641 : Int) = (911138137646225391177997703363410861242978841871736245904171390625 : Int) * 1004209324902177707404263949091983289237447079361 * 1002102452298255633504481 := rfl
  have hBridge15 : (q11EdgeS000G015082P07LogP2 * (q11EdgeS000G015082P07LogY ^ 2)) = N3.frac (911138137646225391177997703363410861242978841871736245904171390625) (1006320627105248029099357658276602670732390660906706380868612830556116641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1006320627105248029099357658276602670732390660906706380868612830556116641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1006320627105248029099357658276602670732390660906706380868612830556116641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (911138137646225391177997703363410861242978841871736245904171390625 : Int) * 1006320627105248029099357658276602670732390660906706380868612830556116641 = (911138137646225391177997703363410861242978841871736245904171390625 : Int) * 1006320627105248029099357658276602670732390660906706380868612830556116641 := rfl
  have hBridge19 : (q11EdgeS000G015082P07LogP2 * (q11EdgeS000G015082P07LogY ^ 2)) = q11EdgeS000G015082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P07LogY ^ 2) 2 q11EdgeS000G015082P07LogP2 q11EdgeS000G015082P07LogP3 q11EdgeS000G015082P07LogP2_exact hBridge19
theorem q11EdgeS000G015082P07LogP4_exact : (q11EdgeS000G015082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P07LogP4 := by
  have hBridge1 : q11EdgeS000G015082P07LogP4 = N3.frac (8833082779584380010287861453458252000939879701775521957740430029375307407577330562890625) (1008436368220487508174536005807675599801436186570329549618248045914928360880518712155069032168321) := rfl
  have hBridge2 : q11EdgeS000G015082P07LogP3 = N3.frac (911138137646225391177997703363410861242978841871736245904171390625) (1006320627105248029099357658276602670732390660906706380868612830556116641) := rfl
  have hBridge3 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hInt4 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98460953585 : Int) * (-98460953585 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1001050674191 * 1001050674191 := rfl
  have hBridge8 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P07LogY ^ 2) = (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) := pow_two q11EdgeS000G015082P07LogY
  have hBridge10 : (q11EdgeS000G015082P07LogY ^ 2) = N3.frac (9694559380867524352225) (1002102452298255633504481) := hBridge9.trans hBridge8
  have hInt11 : (1006320627105248029099357658276602670732390660906706380868612830556116641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1008436368220487508174536005807675599801436186570329549618248045914928360880518712155069032168321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (911138137646225391177997703363410861242978841871736245904171390625 : Int) * (9694559380867524352225 : Int) * (1008436368220487508174536005807675599801436186570329549618248045914928360880518712155069032168321 : Int) = (8833082779584380010287861453458252000939879701775521957740430029375307407577330562890625 : Int) * 1006320627105248029099357658276602670732390660906706380868612830556116641 * 1002102452298255633504481 := rfl
  have hBridge15 : (q11EdgeS000G015082P07LogP3 * (q11EdgeS000G015082P07LogY ^ 2)) = N3.frac (8833082779584380010287861453458252000939879701775521957740430029375307407577330562890625) (1008436368220487508174536005807675599801436186570329549618248045914928360880518712155069032168321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1008436368220487508174536005807675599801436186570329549618248045914928360880518712155069032168321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008436368220487508174536005807675599801436186570329549618248045914928360880518712155069032168321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8833082779584380010287861453458252000939879701775521957740430029375307407577330562890625 : Int) * 1008436368220487508174536005807675599801436186570329549618248045914928360880518712155069032168321 = (8833082779584380010287861453458252000939879701775521957740430029375307407577330562890625 : Int) * 1008436368220487508174536005807675599801436186570329549618248045914928360880518712155069032168321 := rfl
  have hBridge19 : (q11EdgeS000G015082P07LogP3 * (q11EdgeS000G015082P07LogY ^ 2)) = q11EdgeS000G015082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P07LogY ^ 2) 3 q11EdgeS000G015082P07LogP3 q11EdgeS000G015082P07LogP4 q11EdgeS000G015082P07LogP3_exact hBridge19
theorem q11EdgeS000G015082P07LogP5_exact : (q11EdgeS000G015082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P07LogP5 := by
  have hBridge1 : q11EdgeS000G015082P07LogP5 = N3.frac (85632845522799138146729425476917346217307396632115668279260685415264092354439044364000756260978884076650390625) (1010556557580497236429632148177586628486447976706950730518570098432740194649042095357757401652661219597853322819499746401) := rfl
  have hBridge2 : q11EdgeS000G015082P07LogP4 = N3.frac (8833082779584380010287861453458252000939879701775521957740430029375307407577330562890625) (1008436368220487508174536005807675599801436186570329549618248045914928360880518712155069032168321) := rfl
  have hBridge3 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hInt4 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98460953585 : Int) * (-98460953585 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1001050674191 * 1001050674191 := rfl
  have hBridge8 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P07LogY ^ 2) = (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) := pow_two q11EdgeS000G015082P07LogY
  have hBridge10 : (q11EdgeS000G015082P07LogY ^ 2) = N3.frac (9694559380867524352225) (1002102452298255633504481) := hBridge9.trans hBridge8
  have hInt11 : (1008436368220487508174536005807675599801436186570329549618248045914928360880518712155069032168321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1010556557580497236429632148177586628486447976706950730518570098432740194649042095357757401652661219597853322819499746401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8833082779584380010287861453458252000939879701775521957740430029375307407577330562890625 : Int) * (9694559380867524352225 : Int) * (1010556557580497236429632148177586628486447976706950730518570098432740194649042095357757401652661219597853322819499746401 : Int) = (85632845522799138146729425476917346217307396632115668279260685415264092354439044364000756260978884076650390625 : Int) * 1008436368220487508174536005807675599801436186570329549618248045914928360880518712155069032168321 * 1002102452298255633504481 := rfl
  have hBridge15 : (q11EdgeS000G015082P07LogP4 * (q11EdgeS000G015082P07LogY ^ 2)) = N3.frac (85632845522799138146729425476917346217307396632115668279260685415264092354439044364000756260978884076650390625) (1010556557580497236429632148177586628486447976706950730518570098432740194649042095357757401652661219597853322819499746401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1010556557580497236429632148177586628486447976706950730518570098432740194649042095357757401652661219597853322819499746401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1010556557580497236429632148177586628486447976706950730518570098432740194649042095357757401652661219597853322819499746401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85632845522799138146729425476917346217307396632115668279260685415264092354439044364000756260978884076650390625 : Int) * 1010556557580497236429632148177586628486447976706950730518570098432740194649042095357757401652661219597853322819499746401 = (85632845522799138146729425476917346217307396632115668279260685415264092354439044364000756260978884076650390625 : Int) * 1010556557580497236429632148177586628486447976706950730518570098432740194649042095357757401652661219597853322819499746401 := rfl
  have hBridge19 : (q11EdgeS000G015082P07LogP4 * (q11EdgeS000G015082P07LogY ^ 2)) = q11EdgeS000G015082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P07LogY ^ 2) 4 q11EdgeS000G015082P07LogP4 q11EdgeS000G015082P07LogP5 q11EdgeS000G015082P07LogP4_exact hBridge19
theorem q11EdgeS000G015082P07LogP6_exact : (q11EdgeS000G015082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P07LogP6 := by
  have hBridge1 : q11EdgeS000G015082P07LogP6 = N3.frac (830172705873431967417641381868789764094914072830293014508652429013016308228699809024346973002094361791939502867257309874746337890625) (1012681204537499654278636835577624314491795718264812665635622934541058060582430359716266978548598361082845798662614182244448159007473778397122881) := rfl
  have hBridge2 : q11EdgeS000G015082P07LogP5 = N3.frac (85632845522799138146729425476917346217307396632115668279260685415264092354439044364000756260978884076650390625) (1010556557580497236429632148177586628486447976706950730518570098432740194649042095357757401652661219597853322819499746401) := rfl
  have hBridge3 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hInt4 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-98460953585 : Int) * (-98460953585 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1001050674191 * 1001050674191 := rfl
  have hBridge8 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P07LogY ^ 2) = (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) := pow_two q11EdgeS000G015082P07LogY
  have hBridge10 : (q11EdgeS000G015082P07LogY ^ 2) = N3.frac (9694559380867524352225) (1002102452298255633504481) := hBridge9.trans hBridge8
  have hInt11 : (1010556557580497236429632148177586628486447976706950730518570098432740194649042095357757401652661219597853322819499746401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1012681204537499654278636835577624314491795718264812665635622934541058060582430359716266978548598361082845798662614182244448159007473778397122881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85632845522799138146729425476917346217307396632115668279260685415264092354439044364000756260978884076650390625 : Int) * (9694559380867524352225 : Int) * (1012681204537499654278636835577624314491795718264812665635622934541058060582430359716266978548598361082845798662614182244448159007473778397122881 : Int) = (830172705873431967417641381868789764094914072830293014508652429013016308228699809024346973002094361791939502867257309874746337890625 : Int) * 1010556557580497236429632148177586628486447976706950730518570098432740194649042095357757401652661219597853322819499746401 * 1002102452298255633504481 := rfl
  have hBridge15 : (q11EdgeS000G015082P07LogP5 * (q11EdgeS000G015082P07LogY ^ 2)) = N3.frac (830172705873431967417641381868789764094914072830293014508652429013016308228699809024346973002094361791939502867257309874746337890625) (1012681204537499654278636835577624314491795718264812665635622934541058060582430359716266978548598361082845798662614182244448159007473778397122881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1012681204537499654278636835577624314491795718264812665635622934541058060582430359716266978548598361082845798662614182244448159007473778397122881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1012681204537499654278636835577624314491795718264812665635622934541058060582430359716266978548598361082845798662614182244448159007473778397122881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (830172705873431967417641381868789764094914072830293014508652429013016308228699809024346973002094361791939502867257309874746337890625 : Int) * 1012681204537499654278636835577624314491795718264812665635622934541058060582430359716266978548598361082845798662614182244448159007473778397122881 = (830172705873431967417641381868789764094914072830293014508652429013016308228699809024346973002094361791939502867257309874746337890625 : Int) * 1012681204537499654278636835577624314491795718264812665635622934541058060582430359716266978548598361082845798662614182244448159007473778397122881 := rfl
  have hBridge19 : (q11EdgeS000G015082P07LogP5 * (q11EdgeS000G015082P07LogY ^ 2)) = q11EdgeS000G015082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P07LogY ^ 2) 5 q11EdgeS000G015082P07LogP5 q11EdgeS000G015082P07LogP6 q11EdgeS000G015082P07LogP5_exact hBridge19
def q11EdgeS000G015082P07LogPositive : QI := ⟨((17035348475 : Rat) / 34359738368), ((272565575601 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082P07LogPositive_exact : logPos q11EdgeS000G015082P07LogArgument q11EdgeS000G015082P07LogK = q11EdgeS000G015082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G015082P07LogArgument q11EdgeS000G015082P07LogK q11EdgeS000G015082P07LogDown q11EdgeS000G015082P07LogUp q11EdgeS000G015082P07LogY q11EdgeS000G015082P07LogH0 q11EdgeS000G015082P07LogP6 q11EdgeS000G015082P07LogPositive
    q11EdgeS000G015082P07LogDown_exact q11EdgeS000G015082P07LogUp_exact q11EdgeS000G015082P07LogY_exact q11EdgeS000G015082P07LogH0_exact q11EdgeS000G015082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P07LogDown = N3.frac (451294860303) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G015082P07LogUp = N3.frac (902589720607) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G015082P07LogY = N3.frac (-98460953585) (1001050674191) := rfl
  have hBridge7 : q11EdgeS000G015082P07LogH0 = N3.frac (702587230240404223830561663808653414686911329311774140516792249321560478164095090077568217988728188306510756431044725647868) (700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893) := rfl
  have hBridge8 : q11EdgeS000G015082P07LogP6 = N3.frac (830172705873431967417641381868789764094914072830293014508652429013016308228699809024346973002094361791939502867257309874746337890625) (1012681204537499654278636835577624314491795718264812665635622934541058060582430359716266978548598361082845798662614182244448159007473778397122881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (451294860303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 451294860302 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G015082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1001050674191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001050674190 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-98460953585 : Int) * 1 < (0 : Int) * 1001050674191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98460953584 rfl
  have hBridge16 : q11EdgeS000G015082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G015082P07LogY) = N3.frac (98460953585) (1001050674191) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-98460953585) (1001050674191))
  have hInt18 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (701051498028946359104660642250667389564074117341613238725254147364401748394430935011824094278488305801011699898419321792299681054757563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-98460953585 : Int) * (702587230240404223830561663808653414686911329311774140516792249321560478164095090077568217988728188306510756431044725647868 : Int) * (701051498028946359104660642250667389564074117341613238725254147364401748394430935011824094278488305801011699898419321792299681054757563 : Int) = (-69177408666114148674218882884744198184839733702377243643427149573537913980285372677653838361059328202028495342260334985073790202206780 : Int) * 1001050674191 * 700315694403284584845735078687067533541108447857916856249369078213888954891786172082925879345294225181312352713913324255893 := rfl
  have hBridge22 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogH0) = N3.frac (-69177408666114148674218882884744198184839733702377243643427149573537913980285372677653838361059328202028495342260334985073790202206780) (701051498028946359104660642250667389564074117341613238725254147364401748394430935011824094278488305801011699898419321792299681054757563) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (701051498028946359104660642250667389564074117341613238725254147364401748394430935011824094278488305801011699898419321792299681054757563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (701051498028946359104660642250667389564074117341613238725254147364401748394430935011824094278488305801011699898419321792299681054757563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-69177408666114148674218882884744198184839733702377243643427149573537913980285372677653838361059328202028495342260334985073790202206780 : Int) * (701051498028946359104660642250667389564074117341613238725254147364401748394430935011824094278488305801011699898419321792299681054757563 : Int) = (-138354817332228297348437765769488396369679467404754487286854299147075827960570745355307676722118656404056990684520669970147580404413560 : Int) * 1 * 701051498028946359104660642250667389564074117341613238725254147364401748394430935011824094278488305801011699898419321792299681054757563 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogH0)) = N3.frac (-138354817332228297348437765769488396369679467404754487286854299147075827960570745355307676722118656404056990684520669970147580404413560) (701051498028946359104660642250667389564074117341613238725254147364401748394430935011824094278488305801011699898419321792299681054757563) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1012681204537499654278636835577624314491795718264812665635622934541058060582430359716266978548598361082845798662614182244448159007473778397122881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1013745202542817997257058822023427634936126315307237811606856196168588032716516833723275706345824924020060443556101773282322971141180395272193991359722264271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98460953585 : Int) * (830172705873431967417641381868789764094914072830293014508652429013016308228699809024346973002094361791939502867257309874746337890625 : Int) * (1013745202542817997257058822023427634936126315307237811606856196168588032716516833723275706345824924020060443556101773282322971141180395272193991359722264271 : Int) = (81739596260537841828563620410358169522672434059506790083486158393948106085354065461244591443694461064186352818940996403829361338697554931640625 : Int) * 1001050674191 * 1012681204537499654278636835577624314491795718264812665635622934541058060582430359716266978548598361082845798662614182244448159007473778397122881 := rfl
  have hBridge32 : ((-q11EdgeS000G015082P07LogY) * q11EdgeS000G015082P07LogP6) = N3.frac (81739596260537841828563620410358169522672434059506790083486158393948106085354065461244591443694461064186352818940996403829361338697554931640625) (1013745202542817997257058822023427634936126315307237811606856196168588032716516833723275706345824924020060443556101773282322971141180395272193991359722264271) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1001050674191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-98460953585 : Int) * (-98460953585 : Int) * (1002102452298255633504481 : Int) = (9694559380867524352225 : Int) * 1001050674191 * 1001050674191 := rfl
  have hBridge37 : (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) = N3.frac (9694559380867524352225) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G015082P07LogY ^ 2) = (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogY) := pow_two q11EdgeS000G015082P07LogY
  have hBridge39 : (q11EdgeS000G015082P07LogY ^ 2) = N3.frac (9694559380867524352225) (1002102452298255633504481) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1002102452298255633504481 - (9694559380867524352225 : Int) * 1) * (1002102452298255633504481 : Int) = (992407892917388109152256 : Int) * 1 * 1002102452298255633504481 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G015082P07LogY ^ 2)) = N3.frac (992407892917388109152256) (1002102452298255633504481) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1013745202542817997257058822023427634936126315307237811606856196168588032716516833723275706345824924020060443556101773282322971141180395272193991359722264271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1002102452298255633504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1003938008637063664379888744410830845892251176002050419959533305113498460368859650925899680639055577833439809667238531625816766804701756263813481114994999296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (992407892917388109152256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (81739596260537841828563620410358169522672434059506790083486158393948106085354065461244591443694461064186352818940996403829361338697554931640625 : Int) * 1002102452298255633504481 * (1003938008637063664379888744410830845892251176002050419959533305113498460368859650925899680639055577833439809667238531625816766804701756263813481114994999296 : Int) = (81739596260537841828563620410358169522672434059506790083486158393948106085354065461244591443694461064186352818940996403829361338697554931640625 : Int) * 1013745202542817997257058822023427634936126315307237811606856196168588032716516833723275706345824924020060443556101773282322971141180395272193991359722264271 * (992407892917388109152256 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G015082P07LogY) * q11EdgeS000G015082P07LogP6) / ((1 : Rat) - (q11EdgeS000G015082P07LogY ^ 2))) = N3.frac (81739596260537841828563620410358169522672434059506790083486158393948106085354065461244591443694461064186352818940996403829361338697554931640625) (1003938008637063664379888744410830845892251176002050419959533305113498460368859650925899680639055577833439809667238531625816766804701756263813481114994999296) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1003938008637063664379888744410830845892251176002050419959533305113498460368859650925899680639055577833439809667238531625816766804701756263813481114994999296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (501969004318531832189944372205415422946125588001025209979766652556749230184429825462949840319527788916719904833619265812908383402350878131906740557497499648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (81739596260537841828563620410358169522672434059506790083486158393948106085354065461244591443694461064186352818940996403829361338697554931640625 : Int) * (501969004318531832189944372205415422946125588001025209979766652556749230184429825462949840319527788916719904833619265812908383402350878131906740557497499648 : Int) = (81739596260537841828563620410358169522672434059506790083486158393948106085354065461244591443694461064186352818940996403829361338697554931640625 : Int) * 1 * 1003938008637063664379888744410830845892251176002050419959533305113498460368859650925899680639055577833439809667238531625816766804701756263813481114994999296 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G015082P07LogY) * q11EdgeS000G015082P07LogP6) / ((1 : Rat) - (q11EdgeS000G015082P07LogY ^ 2)))) = N3.frac (81739596260537841828563620410358169522672434059506790083486158393948106085354065461244591443694461064186352818940996403829361338697554931640625) (501969004318531832189944372205415422946125588001025209979766652556749230184429825462949840319527788916719904833619265812908383402350878131906740557497499648) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G015082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G015082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G015082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G015082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((902589720607 : Int) * 549755813888 - (451294860303 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS000G015082P07LogUp - q11EdgeS000G015082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (902589720606 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (451294860303 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (902589720606 : Int) = (1 : Int) * 1099511627776 * (451294860303 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G015082P07LogUp - q11EdgeS000G015082P07LogDown) / q11EdgeS000G015082P07LogDown) = N3.frac (1) (902589720606) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (701051498028946359104660642250667389564074117341613238725254147364401748394430935011824094278488305801011699898419321792299681054757563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (501969004318531832189944372205415422946125588001025209979766652556749230184429825462949840319527788916719904833619265812908383402350878131906740557497499648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5521659047503850154089388094259569652407381468011277309777433178124241532028728080092448243514805678083918953169811923941992217425859659450974146132472496128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-138354817332228297348437765769488396369679467404754487286854299147075827960570745355307676722118656404056990684520669970147580404413560 : Int) * 501969004318531832189944372205415422946125588001025209979766652556749230184429825462949840319527788916719904833619265812908383402350878131906740557497499648 - (81739596260537841828563620410358169522672434059506790083486158393948106085354065461244591443694461064186352818940996403829361338697554931640625 : Int) * 701051498028946359104660642250667389564074117341613238725254147364401748394430935011824094278488305801011699898419321792299681054757563) * (5521659047503850154089388094259569652407381468011277309777433178124241532028728080092448243514805678083918953169811923941992217425859659450974146132472496128 : Int) = (-1089717561458413520470223107918816779540654283284249780283580352613275694249541106771892723064566925759277279327501890176730552286106590759810760917045118235 : Int) * 701051498028946359104660642250667389564074117341613238725254147364401748394430935011824094278488305801011699898419321792299681054757563 * 501969004318531832189944372205415422946125588001025209979766652556749230184429825462949840319527788916719904833619265812908383402350878131906740557497499648 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P07LogY) * q11EdgeS000G015082P07LogP6) / ((1 : Rat) - (q11EdgeS000G015082P07LogY ^ 2))))) = N3.frac (-1089717561458413520470223107918816779540654283284249780283580352613275694249541106771892723064566925759277279327501890176730552286106590759810760917045118235) (5521659047503850154089388094259569652407381468011277309777433178124241532028728080092448243514805678083918953169811923941992217425859659450974146132472496128) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G015082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5521659047503850154089388094259569652407381468011277309777433178124241532028728080092448243514805678083918953169811923941992217425859659450974146132472496128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2632932208778309895558065459375176264003458723073614745033947552740212217344631233259414788968470419923743702492624246569629772866182164884078095499264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1089717561458413520470223107918816779540654283284249780283580352613275694249541106771892723064566925759277279327501890176730552286106590759810760917045118235 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5521659047503850154089388094259569652407381468011277309777433178124241532028728080092448243514805678083918953169811923941992217425859659450974146132472496128) * (2632932208778309895558065459375176264003458723073614745033947552740212217344631233259414788968470419923743702492624246569629772866182164884078095499264000000000000000000000 : Int) = (1305391711870285671629487320696431950261818448535223794091682550101612183401046534181246841794965843168513763163582706431702092885956665902290936944999726048421289804284713 : Int) * 5521659047503850154089388094259569652407381468011277309777433178124241532028728080092448243514805678083918953169811923941992217425859659450974146132472496128 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P07LogY) * q11EdgeS000G015082P07LogP6) / ((1 : Rat) - (q11EdgeS000G015082P07LogY ^ 2))))) + ((q11EdgeS000G015082P07LogK : Rat) * L2.lo)) = N3.frac (1305391711870285671629487320696431950261818448535223794091682550101612183401046534181246841794965843168513763163582706431702092885956665902290936944999726048421289804284713) (2632932208778309895558065459375176264003458723073614745033947552740212217344631233259414788968470419923743702492624246569629772866182164884078095499264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (701051498028946359104660642250667389564074117341613238725254147364401748394430935011824094278488305801011699898419321792299681054757563 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (501969004318531832189944372205415422946125588001025209979766652556749230184429825462949840319527788916719904833619265812908383402350878131906740557497499648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (1840553015834616718029796031419856550802460489337092436592477726041413844009576026697482747838268559361306317723270641313997405808619886483658048710824165376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-138354817332228297348437765769488396369679467404754487286854299147075827960570745355307676722118656404056990684520669970147580404413560 : Int) * 501969004318531832189944372205415422946125588001025209979766652556749230184429825462949840319527788916719904833619265812908383402350878131906740557497499648 + (81739596260537841828563620410358169522672434059506790083486158393948106085354065461244591443694461064186352818940996403829361338697554931640625 : Int) * 701051498028946359104660642250667389564074117341613238725254147364401748394430935011824094278488305801011699898419321792299681054757563) * (1840553015834616718029796031419856550802460489337092436592477726041413844009576026697482747838268559361306317723270641313997405808619886483658048710824165376 : Int) = (-363239187152205083117497091799529459963875467851583662244757067743812999588291416146004977874806514915838667061363263471571283455074114936786471569516341495 : Int) * 701051498028946359104660642250667389564074117341613238725254147364401748394430935011824094278488305801011699898419321792299681054757563 * 501969004318531832189944372205415422946125588001025209979766652556749230184429825462949840319527788916719904833619265812908383402350878131906740557497499648 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P07LogY) * q11EdgeS000G015082P07LogP6) / ((1 : Rat) - (q11EdgeS000G015082P07LogY ^ 2))))) = N3.frac (-363239187152205083117497091799529459963875467851583662244757067743812999588291416146004977874806514915838667061363263471571283455074114936786471569516341495) (1840553015834616718029796031419856550802460489337092436592477726041413844009576026697482747838268559361306317723270641313997405808619886483658048710824165376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (1840553015834616718029796031419856550802460489337092436592477726041413844009576026697482747838268559361306317723270641313997405808619886483658048710824165376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (902589720606 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5521659047503850154089388094259569652407381468011277309777433178124241532028728080092448243514805678083918953169811923941992217425859659450974146132472496128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-363239187152205083117497091799529459963875467851583662244757067743812999588291416146004977874806514915838667061363263471571283455074114936786471569516341495 : Int) * 902589720606 + (1 : Int) * 1840553015834616718029796031419856550802460489337092436592477726041413844009576026697482747838268559361306317723270641313997405808619886483658048710824165376) * (5521659047503850154089388094259569652407381468011277309777433178124241532028728080092448243514805678083918953169811923941992217425859659450974146132472496128 : Int) = (-1089717561450497675751280084391720490520919158302989432386584000041179987123541483782351591149434938559364274474789386940881057965593286301637810607888890597 : Int) * 1840553015834616718029796031419856550802460489337092436592477726041413844009576026697482747838268559361306317723270641313997405808619886483658048710824165376 * 902589720606 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P07LogY) * q11EdgeS000G015082P07LogP6) / ((1 : Rat) - (q11EdgeS000G015082P07LogY ^ 2))))) + ((q11EdgeS000G015082P07LogUp - q11EdgeS000G015082P07LogDown) / q11EdgeS000G015082P07LogDown)) = N3.frac (-1089717561450497675751280084391720490520919158302989432386584000041179987123541483782351591149434938559364274474789386940881057965593286301637810607888890597) (5521659047503850154089388094259569652407381468011277309777433178124241532028728080092448243514805678083918953169811923941992217425859659450974146132472496128) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G015082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5521659047503850154089388094259569652407381468011277309777433178124241532028728080092448243514805678083918953169811923941992217425859659450974146132472496128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2632932208778309895558065459375176264003458723073614745033947552740212217344631233259414788968470419923743702492624246569629772866182164884078095499264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1089717561450497675751280084391720490520919158302989432386584000041179987123541483782351591149434938559364274474789386940881057965593286301637810607888890597 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5521659047503850154089388094259569652407381468011277309777433178124241532028728080092448243514805678083918953169811923941992217425859659450974146132472496128) * (2632932208778309895558065459375176264003458723073614745033947552740212217344631233259414788968470419923743702492624246569629772866182164884078095499264000000000000000000000 : Int) = (1305391711874060240532678258966333292259835050610571655166799534488107289352249430379359984498575650793333257933741144596381340395761923881738751183825565709757699442752727 : Int) * 5521659047503850154089388094259569652407381468011277309777433178124241532028728080092448243514805678083918953169811923941992217425859659450974146132472496128 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P07LogY) * q11EdgeS000G015082P07LogP6) / ((1 : Rat) - (q11EdgeS000G015082P07LogY ^ 2))))) + ((q11EdgeS000G015082P07LogUp - q11EdgeS000G015082P07LogDown) / q11EdgeS000G015082P07LogDown)) + ((q11EdgeS000G015082P07LogK : Rat) * L2.hi)) = N3.frac (1305391711874060240532678258966333292259835050610571655166799534488107289352249430379359984498575650793333257933741144596381340395761923881738751183825565709757699442752727) (2632932208778309895558065459375176264003458723073614745033947552740212217344631233259414788968470419923743702492624246569629772866182164884078095499264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2632932208778309895558065459375176264003458723073614745033947552740212217344631233259414788968470419923743702492624246569629772866182164884078095499264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (545131151200 : Int) * 2632932208778309895558065459375176264003458723073614745033947552740212217344631233259414788968470419923743702492624246569629772866182164884078095499264000000000000000000000 ≤ (1305391711870285671629487320696431950261818448535223794091682550101612183401046534181246841794965843168513763163582706431702092885956665902290936944999726048421289804284713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 918161223547036025140158088465697239949188408542219539183685399774691293365426286554703348355076453095603871189383679007756165059997097711502298656960547722517249982988288 rfl
  have hInt115 : (1305391711870285671629487320696431950261818448535223794091682550101612183401046534181246841794965843168513763163582706431702092885956665902290936944999726048421289804284713 : Int) * 1099511627776 < ((545131151200 : Int)+1) * 2632932208778309895558065459375176264003458723073614745033947552740212217344631233259414788968470419923743702492624246569629772866182164884078095499264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1714770985231273870417907370909479024054270314531395205850262152965520923979204946704711440613393966828139831303240567561873607806185067172575796842303452277482750017011711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P07LogY) * q11EdgeS000G015082P07LogP6) / ((1 : Rat) - (q11EdgeS000G015082P07LogY ^ 2))))) + ((q11EdgeS000G015082P07LogK : Rat) * L2.lo))) = N3.frac (545131151200) 1099511627776 := root129_rdn_cert (545131151200 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2632932208778309895558065459375176264003458723073614745033947552740212217344631233259414788968470419923743702492624246569629772866182164884078095499264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((545131151202 : Int)-1) * 2632932208778309895558065459375176264003458723073614745033947552740212217344631233259414788968470419923743702492624246569629772866182164884078095499264000000000000000000000 < (1305391711874060240532678258966333292259835050610571655166799534488107289352249430379359984498575650793333257933741144596381340395761923881738751183825565709757699442752727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2435411413668865627254050396256627287283916217610389706569348502899160300053738367160285652110105026086683504565080810870900113940093920204093588163672880850018990032945151 rfl
  have hInt119 : (1305391711874060240532678258966333292259835050610571655166799534488107289352249430379359984498575650793333257933741144596381340395761923881738751183825565709757699442752727 : Int) * 1099511627776 ≤ (545131151202 : Int) * 2632932208778309895558065459375176264003458723073614745033947552740212217344631233259414788968470419923743702492624246569629772866182164884078095499264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 197520795109444268304015063118548976719542505463225038464599049841051917290892866099129136858365393837060197927543435698729658926088244679984507335591119149981009967054848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P07LogY) * q11EdgeS000G015082P07LogP6) / ((1 : Rat) - (q11EdgeS000G015082P07LogY ^ 2))))) + ((q11EdgeS000G015082P07LogUp - q11EdgeS000G015082P07LogDown) / q11EdgeS000G015082P07LogDown)) + ((q11EdgeS000G015082P07LogK : Rat) * L2.hi))) = N3.frac (545131151202) 1099511627776 := root129_rup_cert (545131151202 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G015082P07LogPositive.lo = N3.frac (17035348475) (34359738368) := rfl
  have hBridge122 : q11EdgeS000G015082P07LogPositive.hi = N3.frac (272565575601) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (545131151200 : Int) * 34359738368 = (17035348475 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS000G015082P07LogY) * q11EdgeS000G015082P07LogP6) / ((1 : Rat) - (q11EdgeS000G015082P07LogY ^ 2))))) + ((q11EdgeS000G015082P07LogK : Rat) * L2.lo))) = q11EdgeS000G015082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (545131151202 : Int) * 549755813888 = (272565575601 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G015082P07LogY * q11EdgeS000G015082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS000G015082P07LogY) * q11EdgeS000G015082P07LogP6) / ((1 : Rat) - (q11EdgeS000G015082P07LogY ^ 2))))) + ((q11EdgeS000G015082P07LogUp - q11EdgeS000G015082P07LogDown) / q11EdgeS000G015082P07LogDown)) + ((q11EdgeS000G015082P07LogK : Rat) * L2.hi))) = q11EdgeS000G015082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G015082P07LogValue : QI := ⟨((17035348475 : Rat) / 34359738368), ((272565575601 : Rat) / 549755813888)⟩
theorem q11EdgeS000G015082P07LogValue_exact : logI q11EdgeS000G015082P07LogArgument = q11EdgeS000G015082P07LogValue := by
  refine q11LogI082_exact q11EdgeS000G015082P07LogArgument q11EdgeS000G015082P07LogK q11EdgeS000G015082P07LogPositive q11EdgeS000G015082P07LogValue q11EdgeS000G015082P07LogK_exact q11EdgeS000G015082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P07LogArgument = N3.frac (641509880880406271004812756344501405487369) (390735434526672438956901724376163375390625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (390735434526672438956901724376163375390625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390735434526672438956901724376163375390624 rfl
  have hInt7 : (0 : Int) * 390735434526672438956901724376163375390625 < (641509880880406271004812756344501405487369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641509880880406271004812756344501405487368 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G015082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P07LogPositive.lo = N3.frac (17035348475) (34359738368) := rfl
  have hBridge10 : q11EdgeS000G015082P07LogPositive.hi = N3.frac (272565575601) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G015082P07LogValue.lo = N3.frac (17035348475) (34359738368) := rfl
  have hBridge12 : q11EdgeS000G015082P07LogValue.hi = N3.frac (272565575601) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (17035348475 : Int) * 34359738368 = (17035348475 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS000G015082P07LogPositive.lo = q11EdgeS000G015082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (272565575601 : Int) * 549755813888 = (272565575601 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G015082P07LogPositive.hi = q11EdgeS000G015082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G015082P07AtanMagnitude : Rat := ((800762347074801560963 : Rat) / 17016003868750000000)
def q11EdgeS000G015082P07AtanReduced : Rat := ((17016003868750000000 : Rat) / 800762347074801560963)
def q11EdgeS000G015082P07AtanRatio : Rat := ((17016003868750000000 : Rat) / 800762347074801560963)
def q11EdgeS000G015082P07AtanDown : Rat := ((23364352957 : Rat) / 1099511627776)
def q11EdgeS000G015082P07AtanUp : Rat := ((11682176479 : Rat) / 549755813888)
def q11EdgeS000G015082P07AtanIndex : Nat := 0
theorem q11EdgeS000G015082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G015082P07AtanArgument = q11EdgeS000G015082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS000G015082P07AtanArgument = N3.frac (800762347074801560963) (17016003868750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17016003868750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17016003868749999999 rfl
  have hInt5 : (0 : Int) * 17016003868750000000 ≤ (800762347074801560963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800762347074801560963 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G015082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G015082P07AtanMagnitude = N3.frac (800762347074801560963) (17016003868750000000) := rfl
  have hInt8 : (17016003868750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (17016003868750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800762347074801560963 : Int) * 17016003868750000000 = (800762347074801560963 : Int) * 17016003868750000000 := rfl
  have hBridge11 : q11EdgeS000G015082P07AtanArgument = q11EdgeS000G015082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G015082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS000G015082P07AtanMagnitude = q11EdgeS000G015082P07AtanReduced := by
  have hBridge1 : q11EdgeS000G015082P07AtanMagnitude = N3.frac (800762347074801560963) (17016003868750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (17016003868750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17016003868749999999 rfl
  have hInt5 : (1 : Int) * 17016003868750000000 < (800762347074801560963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783746343206051560962 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G015082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (17016003868750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (800762347074801560963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (800762347074801560963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 17016003868750000000 * (800762347074801560963 : Int) = (17016003868750000000 : Int) * 1 * (800762347074801560963 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G015082P07AtanMagnitude) = N3.frac (17016003868750000000) (800762347074801560963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G015082P07AtanReduced = N3.frac (17016003868750000000) (800762347074801560963) := rfl
  have hInt14 : (800762347074801560963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (800762347074801560963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (17016003868750000000 : Int) * 800762347074801560963 = (17016003868750000000 : Int) * 800762347074801560963 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G015082P07AtanMagnitude) = q11EdgeS000G015082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G015082P07AtanIndex_exact : atIdx q11EdgeS000G015082P07AtanReduced = q11EdgeS000G015082P07AtanIndex := by
  have hBridge1 : q11EdgeS000G015082P07AtanReduced = N3.frac (17016003868750000000) (800762347074801560963) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (800762347074801560963 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800762347074801560962 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (17016003868750000000 : Int) * 8 < (1 : Int) * 800762347074801560963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 664634316124801560962 rfl
  have hBridge13 : q11EdgeS000G015082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G015082P07AtanIndex]
theorem q11EdgeS000G015082P07AtanRatio_exact : (q11EdgeS000G015082P07AtanReduced - (q11EdgeS000G015082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS000G015082P07AtanReduced * ((q11EdgeS000G015082P07AtanIndex : Rat) / 4)) = q11EdgeS000G015082P07AtanRatio := by
  have hBridge1 : q11EdgeS000G015082P07AtanReduced = N3.frac (17016003868750000000) (800762347074801560963) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G015082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G015082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G015082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G015082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (800762347074801560963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (800762347074801560963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((17016003868750000000 : Int) * 1 - (0 : Int) * 800762347074801560963) * (800762347074801560963 : Int) = (17016003868750000000 : Int) * 800762347074801560963 * 1 := rfl
  have hBridge16 : (q11EdgeS000G015082P07AtanReduced - ((q11EdgeS000G015082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (17016003868750000000) (800762347074801560963) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (800762347074801560963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17016003868750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 800762347074801560963 * 1 := rfl
  have hBridge22 : (q11EdgeS000G015082P07AtanReduced * ((q11EdgeS000G015082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G015082P07AtanReduced * ((q11EdgeS000G015082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (800762347074801560963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (800762347074801560963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (17016003868750000000 : Int) * 1 * (800762347074801560963 : Int) = (17016003868750000000 : Int) * 800762347074801560963 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P07AtanReduced - ((q11EdgeS000G015082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P07AtanReduced * ((q11EdgeS000G015082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (17016003868750000000) (800762347074801560963) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G015082P07AtanRatio = N3.frac (17016003868750000000) (800762347074801560963) := rfl
  have hInt35 : (800762347074801560963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (800762347074801560963 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (17016003868750000000 : Int) * 800762347074801560963 = (17016003868750000000 : Int) * 800762347074801560963 := rfl
  have hBridge38 : ((q11EdgeS000G015082P07AtanReduced - ((q11EdgeS000G015082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G015082P07AtanReduced * ((q11EdgeS000G015082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G015082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G015082P07AtanDown_exact : rdn q11EdgeS000G015082P07AtanRatio = q11EdgeS000G015082P07AtanDown := by
  have hBridge1 : q11EdgeS000G015082P07AtanRatio = N3.frac (17016003868750000000) (800762347074801560963) := rfl
  have hInt2 : 0 < (800762347074801560963 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23364352957 : Int) * 800762347074801560963 ≤ (17016003868750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 240625807325915182409 rfl
  have hInt4 : (17016003868750000000 : Int) * 1099511627776 < ((23364352957 : Int)+1) * 800762347074801560963 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560136539748886378553 rfl
  have hBridge5 : (rdn q11EdgeS000G015082P07AtanRatio) = N3.frac (23364352957) 1099511627776 := root129_rdn_cert (23364352957 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23364352957 : Int) * 1099511627776 = (23364352957 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G015082P07AtanRatio) = q11EdgeS000G015082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G015082P07AtanUp_exact : rup q11EdgeS000G015082P07AtanRatio = q11EdgeS000G015082P07AtanUp := by
  have hBridge1 : q11EdgeS000G015082P07AtanRatio = N3.frac (17016003868750000000) (800762347074801560963) := rfl
  have hInt2 : 0 < (800762347074801560963 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23364352958 : Int)-1) * 800762347074801560963 < (17016003868750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 240625807325915182408 rfl
  have hInt4 : (17016003868750000000 : Int) * 1099511627776 ≤ (23364352958 : Int) * 800762347074801560963 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 560136539748886378554 rfl
  have hBridge5 : (rup q11EdgeS000G015082P07AtanRatio) = N3.frac (23364352958) 1099511627776 := root129_rup_cert (23364352958 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G015082P07AtanUp = N3.frac (11682176479) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23364352958 : Int) * 549755813888 = (11682176479 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G015082P07AtanRatio) = q11EdgeS000G015082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G015082P07AtanH0 : Rat := ((813286312620863778717136859708383191526394247585171520829927169941225028159667378222880755863714333240435608023991445301703 : Rat) / (315 * 2 ^ 400))
def q11EdgeS000G015082P07AtanH1 : Rat := ((224217894269691514355541777296584783144225777267144567213861747617391379296422566730262947225963313 : Rat) / (315 * 2 ^ 320))
def q11EdgeS000G015082P07AtanH2 : Rat := ((111275475628058419199441801332235758996598620186133412598632929717959167383 : Rat) / (315 * 2 ^ 240))
def q11EdgeS000G015082P07AtanH3 : Rat := ((13148896833795681539712782209650781396932501787949 : Rat) / (63 * 2 ^ 160))
def q11EdgeS000G015082P07AtanH4 : Rat := ((1208479179896275222724845 : Rat) / (9 * 2 ^ 80))
def q11EdgeS000G015082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G015082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G015082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G015082P07AtanP1 : Rat := ((545892989099274643849 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G015082P07AtanP2 : Rat := ((297999155547740785135137604233345793534801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G015082P07AtanP3 : Rat := ((162675649771015909428931754662102607699161911753018656062089049 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G015082P07AtanP4 : Rat := ((88803496707166607558635101440979918462196790518638048055563654873993976170398109601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G015082P07AtanP5 : Rat := ((48477206259942772629323117497223785858408157581321830411065933856185618820217902326527152656182142494249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G015082P07AtanP6 : Rat := ((26463367028422228505818917725255329447621631511395697160009875277536811448612822826350765167182410679580038464451338005724401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G015082P07AtanH6_exact : hsum (-q11EdgeS000G015082P07AtanDown ^ 2) 6 0 = q11EdgeS000G015082P07AtanH6 := by
  have hBridge1 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23364352957 : Int) * (23364352957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (545892989099274643849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07AtanDown ^ 2) = (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) := pow_two q11EdgeS000G015082P07AtanDown
  have hBridge8 : (q11EdgeS000G015082P07AtanDown ^ 2) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P07AtanDown ^ 2)) = N3.frac (-545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G015082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G015082P07AtanH5_exact : hsum (-q11EdgeS000G015082P07AtanDown ^ 2) 5 1 = q11EdgeS000G015082P07AtanH5 := by
  have hBridge1 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23364352957 : Int) * (23364352957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (545892989099274643849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07AtanDown ^ 2) = (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) := pow_two q11EdgeS000G015082P07AtanDown
  have hBridge8 : (q11EdgeS000G015082P07AtanDown ^ 2) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P07AtanDown ^ 2)) = N3.frac (-545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-545892989099274643849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH6)) = q11EdgeS000G015082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P07AtanDown ^ 2) 5 0 q11EdgeS000G015082P07AtanH6 q11EdgeS000G015082P07AtanH5 q11EdgeS000G015082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ef55b80926852214 : q11EdgeS000G015082P07AtanH4 = N3.frac (1208479179896275222724845) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P07AtanH4_exact : hsum (-q11EdgeS000G015082P07AtanDown ^ 2) 4 2 = q11EdgeS000G015082P07AtanH4 := by
  have hBridge1 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23364352957 : Int) * (23364352957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (545892989099274643849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07AtanDown ^ 2) = (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) := pow_two q11EdgeS000G015082P07AtanDown
  have hBridge8 : (q11EdgeS000G015082P07AtanDown ^ 2) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P07AtanDown ^ 2)) = N3.frac (-545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P07AtanH4 = N3.frac (1208479179896275222724845) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ef55b80926852214
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-545892989099274643849 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-49626635372661331259 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH5) = N3.frac (-49626635372661331259) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-49626635372661331259 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1208479179896275222724845 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH5)) = N3.frac (1208479179896275222724845) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1208479179896275222724845 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1208479179896275222724845 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH5)) = q11EdgeS000G015082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P07AtanDown ^ 2) 4 1 q11EdgeS000G015082P07AtanH5 q11EdgeS000G015082P07AtanH4 q11EdgeS000G015082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7b4e7b4178e6acdc : q11EdgeS000G015082P07AtanH3 = N3.frac (13148896833795681539712782209650781396932501787949) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P07AtanH3_exact : hsum (-q11EdgeS000G015082P07AtanDown ^ 2) 3 3 = q11EdgeS000G015082P07AtanH3 := by
  have hBridge1 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23364352957 : Int) * (23364352957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (545892989099274643849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07AtanDown ^ 2) = (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) := pow_two q11EdgeS000G015082P07AtanDown
  have hBridge8 : (q11EdgeS000G015082P07AtanDown ^ 2) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P07AtanDown ^ 2)) = N3.frac (-545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P07AtanH3 = N3.frac (13148896833795681539712782209650781396932501787949) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7b4e7b4178e6acdc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P07AtanH4 = N3.frac (1208479179896275222724845) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ef55b80926852214
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-545892989099274643849 : Int) * (1208479179896275222724845 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-659700311777817731483040685109397138698728405 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH4) = N3.frac (-659700311777817731483040685109397138698728405) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-659700311777817731483040685109397138698728405 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13148896833795681539712782209650781396932501787949 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH4)) = N3.frac (13148896833795681539712782209650781396932501787949) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13148896833795681539712782209650781396932501787949 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13148896833795681539712782209650781396932501787949 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH4)) = q11EdgeS000G015082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P07AtanDown ^ 2) 3 2 q11EdgeS000G015082P07AtanH4 q11EdgeS000G015082P07AtanH3 q11EdgeS000G015082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_db21f87e79fa3d8e : q11EdgeS000G015082P07AtanH2 = N3.frac (111275475628058419199441801332235758996598620186133412598632929717959167383) (((315 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P07AtanH2_exact : hsum (-q11EdgeS000G015082P07AtanDown ^ 2) 2 4 = q11EdgeS000G015082P07AtanH2 := by
  have hBridge1 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23364352957 : Int) * (23364352957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (545892989099274643849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07AtanDown ^ 2) = (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) := pow_two q11EdgeS000G015082P07AtanDown
  have hBridge8 : (q11EdgeS000G015082P07AtanDown ^ 2) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P07AtanDown ^ 2)) = N3.frac (-545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P07AtanH2 = N3.frac (111275475628058419199441801332235758996598620186133412598632929717959167383) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db21f87e79fa3d8e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P07AtanH3 = N3.frac (13148896833795681539712782209650781396932501787949) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7b4e7b4178e6acdc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-545892989099274643849 : Int) * (13148896833795681539712782209650781396932501787949 : Int) * (((63 * 2 ^ 240 : Nat) : Int) : Int) = (-7177890595958712861188242913621500106573063406116352605652192695175701 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH3) = N3.frac (-7177890595958712861188242913621500106573063406116352605652192695175701) (((63 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((63 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 240 : Nat) : Int) + (-7177890595958712861188242913621500106573063406116352605652192695175701 : Int) * 5) * (((315 * 2 ^ 240 : Nat) : Int) : Int) = (111275475628058419199441801332235758996598620186133412598632929717959167383 : Int) * 5 * ((63 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH3)) = N3.frac (111275475628058419199441801332235758996598620186133412598632929717959167383) (((315 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (111275475628058419199441801332235758996598620186133412598632929717959167383 : Int) * ((315 * 2 ^ 240 : Nat) : Int) = (111275475628058419199441801332235758996598620186133412598632929717959167383 : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH3)) = q11EdgeS000G015082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P07AtanDown ^ 2) 2 3 q11EdgeS000G015082P07AtanH3 q11EdgeS000G015082P07AtanH2 q11EdgeS000G015082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5f3cb69bedd87457 : q11EdgeS000G015082P07AtanH1 = N3.frac (224217894269691514355541777296584783144225777267144567213861747617391379296422566730262947225963313) (((315 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P07AtanH1_exact : hsum (-q11EdgeS000G015082P07AtanDown ^ 2) 1 5 = q11EdgeS000G015082P07AtanH1 := by
  have hBridge1 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23364352957 : Int) * (23364352957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (545892989099274643849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07AtanDown ^ 2) = (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) := pow_two q11EdgeS000G015082P07AtanDown
  have hBridge8 : (q11EdgeS000G015082P07AtanDown ^ 2) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P07AtanDown ^ 2)) = N3.frac (-545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P07AtanH1 = N3.frac (224217894269691514355541777296584783144225777267144567213861747617391379296422566730262947225963313) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f3cb69bedd87457
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P07AtanH2 = N3.frac (111275475628058419199441801332235758996598620186133412598632929717959167383) (((315 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db21f87e79fa3d8e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-545892989099274643849 : Int) * (111275475628058419199441801332235758996598620186133412598632929717959167383 : Int) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (-60744502004044295935501851218188889058197580303973630577621203941691910544691022148071902377167 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH2) = N3.frac (-60744502004044295935501851218188889058197580303973630577621203941691910544691022148071902377167) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 320 : Nat) : Int) + (-60744502004044295935501851218188889058197580303973630577621203941691910544691022148071902377167 : Int) * 3) * (((315 * 2 ^ 320 : Nat) : Int) : Int) = (224217894269691514355541777296584783144225777267144567213861747617391379296422566730262947225963313 : Int) * 3 * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH2)) = N3.frac (224217894269691514355541777296584783144225777267144567213861747617391379296422566730262947225963313) (((315 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (224217894269691514355541777296584783144225777267144567213861747617391379296422566730262947225963313 : Int) * ((315 * 2 ^ 320 : Nat) : Int) = (224217894269691514355541777296584783144225777267144567213861747617391379296422566730262947225963313 : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH2)) = q11EdgeS000G015082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P07AtanDown ^ 2) 1 4 q11EdgeS000G015082P07AtanH2 q11EdgeS000G015082P07AtanH1 q11EdgeS000G015082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_5b0617aa3ba37496 : q11EdgeS000G015082P07AtanH0 = N3.frac (813286312620863778717136859708383191526394247585171520829927169941225028159667378222880755863714333240435608023991445301703) (((315 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P07AtanH0_exact : hsum (-q11EdgeS000G015082P07AtanDown ^ 2) 0 6 = q11EdgeS000G015082P07AtanH0 := by
  have hBridge1 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (23364352957 : Int) * (23364352957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (545892989099274643849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G015082P07AtanDown ^ 2) = (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) := pow_two q11EdgeS000G015082P07AtanDown
  have hBridge8 : (q11EdgeS000G015082P07AtanDown ^ 2) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G015082P07AtanDown ^ 2)) = N3.frac (-545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G015082P07AtanH0 = N3.frac (813286312620863778717136859708383191526394247585171520829927169941225028159667378222880755863714333240435608023991445301703) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b0617aa3ba37496
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G015082P07AtanH1 = N3.frac (224217894269691514355541777296584783144225777267144567213861747617391379296422566730262947225963313) (((315 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5f3cb69bedd87457
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-545892989099274643849 : Int) * (224217894269691514355541777296584783144225777267144567213861747617391379296422566730262947225963313 : Int) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (-122398976512427024477679472565548887463077156033885711730527369078972775637598085457530419529083661873891147424015111737 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((315 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH1) = N3.frac (-122398976512427024477679472565548887463077156033885711730527369078972775637598085457530419529083661873891147424015111737) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 400 : Nat) : Int) + (-122398976512427024477679472565548887463077156033885711730527369078972775637598085457530419529083661873891147424015111737 : Int) * 1) * (((315 * 2 ^ 400 : Nat) : Int) : Int) = (813286312620863778717136859708383191526394247585171520829927169941225028159667378222880755863714333240435608023991445301703 : Int) * 1 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH1)) = N3.frac (813286312620863778717136859708383191526394247585171520829927169941225028159667378222880755863714333240435608023991445301703) (((315 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (813286312620863778717136859708383191526394247585171520829927169941225028159667378222880755863714333240435608023991445301703 : Int) * ((315 * 2 ^ 400 : Nat) : Int) = (813286312620863778717136859708383191526394247585171520829927169941225028159667378222880755863714333240435608023991445301703 : Int) * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G015082P07AtanDown ^ 2)) * q11EdgeS000G015082P07AtanH1)) = q11EdgeS000G015082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G015082P07AtanDown ^ 2) 0 5 q11EdgeS000G015082P07AtanH1 q11EdgeS000G015082P07AtanH0 q11EdgeS000G015082P07AtanH1_exact hBridge33
theorem q11EdgeS000G015082P07AtanP0_exact : (q11EdgeS000G015082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G015082P07AtanP0 := by
  have hBridge1 : q11EdgeS000G015082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G015082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f6648e0ad6f094f1 : q11EdgeS000G015082P07AtanP1 = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P07AtanP1_exact : (q11EdgeS000G015082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G015082P07AtanP1 := by
  have hBridge1 : q11EdgeS000G015082P07AtanP1 = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6648e0ad6f094f1
  have hBridge2 : q11EdgeS000G015082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23364352957 : Int) * (23364352957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (545892989099274643849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P07AtanDown ^ 2) = (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) := pow_two q11EdgeS000G015082P07AtanDown
  have hBridge10 : (q11EdgeS000G015082P07AtanDown ^ 2) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (545892989099274643849 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (545892989099274643849 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P07AtanP0 * (q11EdgeS000G015082P07AtanDown ^ 2)) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (545892989099274643849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (545892989099274643849 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P07AtanP0 * (q11EdgeS000G015082P07AtanDown ^ 2)) = q11EdgeS000G015082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P07AtanDown ^ 2) 0 q11EdgeS000G015082P07AtanP0 q11EdgeS000G015082P07AtanP1 q11EdgeS000G015082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_13f33f026ef4281c : q11EdgeS000G015082P07AtanP2 = N3.frac (297999155547740785135137604233345793534801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P07AtanP2_exact : (q11EdgeS000G015082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G015082P07AtanP2 := by
  have hBridge1 : q11EdgeS000G015082P07AtanP2 = N3.frac (297999155547740785135137604233345793534801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13f33f026ef4281c
  have hBridge2 : q11EdgeS000G015082P07AtanP1 = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f6648e0ad6f094f1
  have hBridge3 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23364352957 : Int) * (23364352957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (545892989099274643849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P07AtanDown ^ 2) = (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) := pow_two q11EdgeS000G015082P07AtanDown
  have hBridge10 : (q11EdgeS000G015082P07AtanDown ^ 2) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (545892989099274643849 : Int) * (545892989099274643849 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (297999155547740785135137604233345793534801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P07AtanP1 * (q11EdgeS000G015082P07AtanDown ^ 2)) = N3.frac (297999155547740785135137604233345793534801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (297999155547740785135137604233345793534801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (297999155547740785135137604233345793534801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P07AtanP1 * (q11EdgeS000G015082P07AtanDown ^ 2)) = q11EdgeS000G015082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P07AtanDown ^ 2) 1 q11EdgeS000G015082P07AtanP1 q11EdgeS000G015082P07AtanP2 q11EdgeS000G015082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_95203c579afe9aa3 : q11EdgeS000G015082P07AtanP3 = N3.frac (162675649771015909428931754662102607699161911753018656062089049) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P07AtanP3_exact : (q11EdgeS000G015082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G015082P07AtanP3 := by
  have hBridge1 : q11EdgeS000G015082P07AtanP3 = N3.frac (162675649771015909428931754662102607699161911753018656062089049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95203c579afe9aa3
  have hBridge2 : q11EdgeS000G015082P07AtanP2 = N3.frac (297999155547740785135137604233345793534801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_13f33f026ef4281c
  have hBridge3 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23364352957 : Int) * (23364352957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (545892989099274643849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P07AtanDown ^ 2) = (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) := pow_two q11EdgeS000G015082P07AtanDown
  have hBridge10 : (q11EdgeS000G015082P07AtanDown ^ 2) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (297999155547740785135137604233345793534801 : Int) * (545892989099274643849 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (162675649771015909428931754662102607699161911753018656062089049 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P07AtanP2 * (q11EdgeS000G015082P07AtanDown ^ 2)) = N3.frac (162675649771015909428931754662102607699161911753018656062089049) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (162675649771015909428931754662102607699161911753018656062089049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (162675649771015909428931754662102607699161911753018656062089049 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P07AtanP2 * (q11EdgeS000G015082P07AtanDown ^ 2)) = q11EdgeS000G015082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P07AtanDown ^ 2) 2 q11EdgeS000G015082P07AtanP2 q11EdgeS000G015082P07AtanP3 q11EdgeS000G015082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d74ffe408268245f : q11EdgeS000G015082P07AtanP4 = N3.frac (88803496707166607558635101440979918462196790518638048055563654873993976170398109601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P07AtanP4_exact : (q11EdgeS000G015082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G015082P07AtanP4 := by
  have hBridge1 : q11EdgeS000G015082P07AtanP4 = N3.frac (88803496707166607558635101440979918462196790518638048055563654873993976170398109601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d74ffe408268245f
  have hBridge2 : q11EdgeS000G015082P07AtanP3 = N3.frac (162675649771015909428931754662102607699161911753018656062089049) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_95203c579afe9aa3
  have hBridge3 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23364352957 : Int) * (23364352957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (545892989099274643849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P07AtanDown ^ 2) = (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) := pow_two q11EdgeS000G015082P07AtanDown
  have hBridge10 : (q11EdgeS000G015082P07AtanDown ^ 2) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (162675649771015909428931754662102607699161911753018656062089049 : Int) * (545892989099274643849 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (88803496707166607558635101440979918462196790518638048055563654873993976170398109601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P07AtanP3 * (q11EdgeS000G015082P07AtanDown ^ 2)) = N3.frac (88803496707166607558635101440979918462196790518638048055563654873993976170398109601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (88803496707166607558635101440979918462196790518638048055563654873993976170398109601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (88803496707166607558635101440979918462196790518638048055563654873993976170398109601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P07AtanP3 * (q11EdgeS000G015082P07AtanDown ^ 2)) = q11EdgeS000G015082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P07AtanDown ^ 2) 3 q11EdgeS000G015082P07AtanP3 q11EdgeS000G015082P07AtanP4 q11EdgeS000G015082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2fcc97168d2de9fb : q11EdgeS000G015082P07AtanP5 = N3.frac (48477206259942772629323117497223785858408157581321830411065933856185618820217902326527152656182142494249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P07AtanP5_exact : (q11EdgeS000G015082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G015082P07AtanP5 := by
  have hBridge1 : q11EdgeS000G015082P07AtanP5 = N3.frac (48477206259942772629323117497223785858408157581321830411065933856185618820217902326527152656182142494249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2fcc97168d2de9fb
  have hBridge2 : q11EdgeS000G015082P07AtanP4 = N3.frac (88803496707166607558635101440979918462196790518638048055563654873993976170398109601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d74ffe408268245f
  have hBridge3 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23364352957 : Int) * (23364352957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (545892989099274643849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P07AtanDown ^ 2) = (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) := pow_two q11EdgeS000G015082P07AtanDown
  have hBridge10 : (q11EdgeS000G015082P07AtanDown ^ 2) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (88803496707166607558635101440979918462196790518638048055563654873993976170398109601 : Int) * (545892989099274643849 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (48477206259942772629323117497223785858408157581321830411065933856185618820217902326527152656182142494249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P07AtanP4 * (q11EdgeS000G015082P07AtanDown ^ 2)) = N3.frac (48477206259942772629323117497223785858408157581321830411065933856185618820217902326527152656182142494249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (48477206259942772629323117497223785858408157581321830411065933856185618820217902326527152656182142494249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (48477206259942772629323117497223785858408157581321830411065933856185618820217902326527152656182142494249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P07AtanP4 * (q11EdgeS000G015082P07AtanDown ^ 2)) = q11EdgeS000G015082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P07AtanDown ^ 2) 4 q11EdgeS000G015082P07AtanP4 q11EdgeS000G015082P07AtanP5 q11EdgeS000G015082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_863dce21bad19181 : q11EdgeS000G015082P07AtanP6 = N3.frac (26463367028422228505818917725255329447621631511395697160009875277536811448612822826350765167182410679580038464451338005724401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P07AtanP6_exact : (q11EdgeS000G015082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G015082P07AtanP6 := by
  have hBridge1 : q11EdgeS000G015082P07AtanP6 = N3.frac (26463367028422228505818917725255329447621631511395697160009875277536811448612822826350765167182410679580038464451338005724401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_863dce21bad19181
  have hBridge2 : q11EdgeS000G015082P07AtanP5 = N3.frac (48477206259942772629323117497223785858408157581321830411065933856185618820217902326527152656182142494249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2fcc97168d2de9fb
  have hBridge3 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (23364352957 : Int) * (23364352957 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (545892989099274643849 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G015082P07AtanDown ^ 2) = (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanDown) := pow_two q11EdgeS000G015082P07AtanDown
  have hBridge10 : (q11EdgeS000G015082P07AtanDown ^ 2) = N3.frac (545892989099274643849) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (48477206259942772629323117497223785858408157581321830411065933856185618820217902326527152656182142494249 : Int) * (545892989099274643849 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26463367028422228505818917725255329447621631511395697160009875277536811448612822826350765167182410679580038464451338005724401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G015082P07AtanP5 * (q11EdgeS000G015082P07AtanDown ^ 2)) = N3.frac (26463367028422228505818917725255329447621631511395697160009875277536811448612822826350765167182410679580038464451338005724401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26463367028422228505818917725255329447621631511395697160009875277536811448612822826350765167182410679580038464451338005724401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26463367028422228505818917725255329447621631511395697160009875277536811448612822826350765167182410679580038464451338005724401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G015082P07AtanP5 * (q11EdgeS000G015082P07AtanDown ^ 2)) = q11EdgeS000G015082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G015082P07AtanDown ^ 2) 5 q11EdgeS000G015082P07AtanP5 q11EdgeS000G015082P07AtanP6 q11EdgeS000G015082P07AtanP5_exact hBridge19
def q11EdgeS000G015082P07AtanSeries : QI := ⟨((298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593 : Rat) / (4095 * 2 ^ 520)), ((298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G015082P07AtanShifted : QI := ⟨((298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593 : Rat) / (4095 * 2 ^ 520)), ((298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223 : Rat) / (4095 * 2 ^ 520))⟩
def q11EdgeS000G015082P07AtanPositive : QI := ⟨((415419868022503821085881040625760817839176383132517271483741398571714314158967139395939266342390868993465839945682491355977792223679820882394243731029439155584743555121937437 : Rat) / (78105926513671875 * 2 ^ 520)), ((415419868022747648150094066346073601162991536925919646822681244911187317844214720409996055495376651213463185150411429782796710960841316920457812104081619288997318830822130659 : Rat) / (78105926513671875 * 2 ^ 520))⟩
def q11EdgeS000G015082P07AtanValue : QI := ⟨((1703747989009 : Rat) / 1099511627776), ((1703747989011 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_592bd1073f6a56ba : q11EdgeS000G015082P07AtanSeries.lo = N3.frac (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_333135653f0043ba : q11EdgeS000G015082P07AtanSeries.hi = N3.frac (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P07AtanSeries_exact : atser q11EdgeS000G015082P07AtanRatio = q11EdgeS000G015082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G015082P07AtanRatio q11EdgeS000G015082P07AtanDown q11EdgeS000G015082P07AtanUp q11EdgeS000G015082P07AtanH0 q11EdgeS000G015082P07AtanP6 q11EdgeS000G015082P07AtanSeries
    q11EdgeS000G015082P07AtanDown_exact q11EdgeS000G015082P07AtanUp_exact q11EdgeS000G015082P07AtanH0_exact q11EdgeS000G015082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P07AtanDown = N3.frac (23364352957) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G015082P07AtanUp = N3.frac (11682176479) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G015082P07AtanH0 = N3.frac (813286312620863778717136859708383191526394247585171520829927169941225028159667378222880755863714333240435608023991445301703) (((315 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5b0617aa3ba37496
  have hBridge7 : q11EdgeS000G015082P07AtanP6 = N3.frac (26463367028422228505818917725255329447621631511395697160009875277536811448612822826350765167182410679580038464451338005724401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_863dce21bad19181
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (23364352957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23364352957 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G015082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((315 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (23364352957 : Int) * (813286312620863778717136859708383191526394247585171520829927169941225028159667378222880755863714333240435608023991445301703 : Int) * (((315 * 2 ^ 440 : Nat) : Int) : Int) = (19001908463170905048163930254701256978628806782114392332054895967110902502884732776518201393322769070849455090303437451977548245185771 : Int) * 1099511627776 * ((315 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanH0) = N3.frac (19001908463170905048163930254701256978628806782114392332054895967110902502884732776518201393322769070849455090303437451977548245185771) (((315 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (23364352957 : Int) * (26463367028422228505818917725255329447621631511395697160009875277536811448612822826350765167182410679580038464451338005724401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (618299447682693197634459922060609070159547642820442436137553231589918396245748460550965597653070956319834251215077358516653391431403757 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanP6) = N3.frac (618299447682693197634459922060609070159547642820442436137553231589918396245748460550965597653070956319834251215077358516653391431403757) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (618299447682693197634459922060609070159547642820442436137553231589918396245748460550965597653070956319834251215077358516653391431403757 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (618299447682693197634459922060609070159547642820442436137553231589918396245748460550965597653070956319834251215077358516653391431403757 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanP6) / (13 : Rat)) = N3.frac (618299447682693197634459922060609070159547642820442436137553231589918396245748460550965597653070956319834251215077358516653391431403757) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((19001908463170905048163930254701256978628806782114392332054895967110902502884732776518201393322769070849455090303437451977548245185771 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (618299447682693197634459922060609070159547642820442436137553231589918396245748460550965597653070956319834251215077358516653391431403757 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanH0) - ((q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanP6) / (13 : Rat))) = N3.frac (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((19001908463170905048163930254701256978628806782114392332054895967110902502884732776518201393322769070849455090303437451977548245185771 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (618299447682693197634459922060609070159547642820442436137553231589918396245748460550965597653070956319834251215077358516653391431403757 : Int) * ((315 * 2 ^ 440 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (298634670920053585505684792627683640629419811910277805951496124766960140860293853936550261860353208289236479668015766207588012242291312618539484024681885465503 : Int) * ((315 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanH0) + ((q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanP6) / (13 : Rat))) = N3.frac (298634670920053585505684792627683640629419811910277805951496124766960140860293853936550261860353208289236479668015766207588012242291312618539484024681885465503) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((11682176479 : Int) * 1099511627776 - (23364352957 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G015082P07AtanUp - q11EdgeS000G015082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((298634670920053585505684792627683640629419811910277805951496124766960140860293853936550261860353208289236479668015766207588012242291312618539484024681885465503 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 520 : Nat) : Int)) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanH0) + ((q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P07AtanUp - q11EdgeS000G015082P07AtanDown)) = N3.frac (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G015082P07AtanSeries.lo = N3.frac (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_592bd1073f6a56ba
  have hBridge52 : q11EdgeS000G015082P07AtanSeries.hi = N3.frac (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_333135653f0043ba
  have hInt53 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanH0) - ((q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanP6) / (13 : Rat))) = q11EdgeS000G015082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanH0) + ((q11EdgeS000G015082P07AtanDown * q11EdgeS000G015082P07AtanP6) / (13 : Rat))) + (q11EdgeS000G015082P07AtanUp - q11EdgeS000G015082P07AtanDown)) = q11EdgeS000G015082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d4b62a8a24131e6d : q11EdgeS000G015082P07AtanShifted.lo = N3.frac (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ffad4b518c15e31d : q11EdgeS000G015082P07AtanShifted.hi = N3.frac (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223) (((4095 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P07AtanShifted_exact : atanS q11EdgeS000G015082P07AtanReduced = q11EdgeS000G015082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G015082P07AtanReduced q11EdgeS000G015082P07AtanRatio q11EdgeS000G015082P07AtanIndex q11EdgeS000G015082P07AtanSeries q11EdgeS000G015082P07AtanShifted
    q11EdgeS000G015082P07AtanIndex_exact q11EdgeS000G015082P07AtanRatio_exact q11EdgeS000G015082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P07AtanSeries.lo = N3.frac (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_592bd1073f6a56ba
  have hBridge5 : q11EdgeS000G015082P07AtanSeries.hi = N3.frac (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_333135653f0043ba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt8 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt9 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G015082P07AtanSeries.lo) = N3.frac (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt13 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt14 : ((0 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) + (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223 : Int) * 1) * (((4095 * 2 ^ 520 : Nat) : Int) : Int) = (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223 : Int) * 1 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G015082P07AtanSeries.hi) = N3.frac (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223) (((4095 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G015082P07AtanShifted.lo = N3.frac (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4b62a8a24131e6d
  have hBridge17 : q11EdgeS000G015082P07AtanShifted.hi = N3.frac (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffad4b518c15e31d
  have hInt18 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt19 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt20 : (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G015082P07AtanSeries.lo) = q11EdgeS000G015082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt23 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt24 : (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) = (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G015082P07AtanSeries.hi) = q11EdgeS000G015082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G015082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_984237595e19e44f : q11EdgeS000G015082P07AtanPositive.lo = N3.frac (415419868022503821085881040625760817839176383132517271483741398571714314158967139395939266342390868993465839945682491355977792223679820882394243731029439155584743555121937437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_02bd23eeec8a44dd : q11EdgeS000G015082P07AtanPositive.hi = N3.frac (415419868022747648150094066346073601162991536925919646822681244911187317844214720409996055495376651213463185150411429782796710960841316920457812104081619288997318830822130659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G015082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G015082P07AtanPositive_exact : atanP q11EdgeS000G015082P07AtanMagnitude = q11EdgeS000G015082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G015082P07AtanMagnitude q11EdgeS000G015082P07AtanReduced q11EdgeS000G015082P07AtanShifted q11EdgeS000G015082P07AtanPositive
    q11EdgeS000G015082P07AtanReduced_exact q11EdgeS000G015082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P07AtanMagnitude = N3.frac (800762347074801560963) (17016003868750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17016003868750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17016003868749999999 rfl
  have hInt7 : (1 : Int) * 17016003868750000000 < (800762347074801560963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 783746343206051560962 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G015082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G015082P07AtanShifted.lo = N3.frac (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4b62a8a24131e6d
  have hBridge24 : q11EdgeS000G015082P07AtanShifted.hi = N3.frac (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223) (((4095 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ffad4b518c15e31d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt33 : ((157079632679489661923 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (298634670932837145819228780815191281285422827932318315345709181629728388609959751207017202074745861781281479289915257490530172363048172078946169553011143736223 : Int) * 100000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (415419868022503821085881040625760817839176383132517271483741398571714314158967139395939266342390868993465839945682491355977792223679820882394243731029439155584743555121937437 : Int) * 100000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P07AtanShifted.hi) = N3.frac (415419868022503821085881040625760817839176383132517271483741398571714314158967139395939266342390868993465839945682491355977792223679820882394243731029439155584743555121937437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4095 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt42 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt43 : ((314159265358979323847 : Int) * ((4095 * 2 ^ 520 : Nat) : Int) - (298634670920053585505295263975643543914910102159379622237295609751983262125527195400648613270718386759089371341494331505106516664025813882673992388080101098593 : Int) * 200000000000000000000) * (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) = (415419868022747648150094066346073601162991536925919646822681244911187317844214720409996055495376651213463185150411429782796710960841316920457812104081619288997318830822130659 : Int) * 200000000000000000000 * ((4095 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P07AtanShifted.lo) = N3.frac (415419868022747648150094066346073601162991536925919646822681244911187317844214720409996055495376651213463185150411429782796710960841316920457812104081619288997318830822130659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G015082P07AtanPositive.lo = N3.frac (415419868022503821085881040625760817839176383132517271483741398571714314158967139395939266342390868993465839945682491355977792223679820882394243731029439155584743555121937437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_984237595e19e44f
  have hBridge46 : q11EdgeS000G015082P07AtanPositive.hi = N3.frac (415419868022747648150094066346073601162991536925919646822681244911187317844214720409996055495376651213463185150411429782796710960841316920457812104081619288997318830822130659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02bd23eeec8a44dd
  have hInt47 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt48 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt49 : (415419868022503821085881040625760817839176383132517271483741398571714314158967139395939266342390868993465839945682491355977792223679820882394243731029439155584743555121937437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (415419868022503821085881040625760817839176383132517271483741398571714314158967139395939266342390868993465839945682491355977792223679820882394243731029439155584743555121937437 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G015082P07AtanShifted.hi) = q11EdgeS000G015082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt52 : (((78105926513671875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt53 : (415419868022747648150094066346073601162991536925919646822681244911187317844214720409996055495376651213463185150411429782796710960841316920457812104081619288997318830822130659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) = (415419868022747648150094066346073601162991536925919646822681244911187317844214720409996055495376651213463185150411429782796710960841316920457812104081619288997318830822130659 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G015082P07AtanShifted.lo) = q11EdgeS000G015082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G015082P07AtanValue_exact : atanI q11EdgeS000G015082P07AtanArgument = q11EdgeS000G015082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G015082P07AtanArgument q11EdgeS000G015082P07AtanMagnitude q11EdgeS000G015082P07AtanPositive q11EdgeS000G015082P07AtanValue
    q11EdgeS000G015082P07AtanMagnitude_exact q11EdgeS000G015082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P07AtanArgument = N3.frac (800762347074801560963) (17016003868750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (17016003868750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17016003868749999999 rfl
  have hInt7 : (0 : Int) * 17016003868750000000 ≤ (800762347074801560963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800762347074801560963 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G015082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G015082P07AtanPositive.lo = N3.frac (415419868022503821085881040625760817839176383132517271483741398571714314158967139395939266342390868993465839945682491355977792223679820882394243731029439155584743555121937437) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_984237595e19e44f
  have hBridge10 : q11EdgeS000G015082P07AtanPositive.hi = N3.frac (415419868022747648150094066346073601162991536925919646822681244911187317844214720409996055495376651213463185150411429782796710960841316920457812104081619288997318830822130659) (((78105926513671875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_02bd23eeec8a44dd
  have hInt11 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt12 : (1703747989009 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) ≤ (415419868022503821085881040625760817839176383132517271483741398571714314158967139395939266342390868993465839945682491355977792223679820882394243731029439155584743555121937437 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 50687212145005177550472215239821725084482454365141973068327063220907960390771578490855778716445820822329170640242070814190823304537778308835769504841657803646613522703450112 rfl
  have hInt13 : (415419868022503821085881040625760817839176383132517271483741398571714314158967139395939266342390868993465839945682491355977792223679820882394243731029439155584743555121937437 : Int) * 1099511627776 < ((1703747989009 : Int)+1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 217403478641688841603608020930358645482060529205785033190354499826165397534771267554084041845045729648328448789805099001464070006570235382231836904728236596353386477296549887 rfl
  have hBridge14 : (rdn q11EdgeS000G015082P07AtanPositive.lo) = N3.frac (1703747989009) 1099511627776 := root129_rdn_cert (1703747989009 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((78105926513671875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 78105926513671875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 78105926513671874)
  have hInt16 : ((1703747989011 : Int)-1) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) < (415419868022747648150094066346073601162991536925919646822681244911187317844214720409996055495376651213463185150411429782796710960841316920457812104081619288997318830822130659 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50687213627018344559655279298828808437566389056885133670922864148449160797241711349333657448874234801774613734340895287238740596078681435442754969301250576898041201645584383 rfl
  have hInt17 : (415419868022747648150094066346073601162991536925919646822681244911187317844214720409996055495376651213463185150411429782796710960841316920457812104081619288997318830822130659 : Int) * 1099511627776 ≤ (1703747989011 : Int) * ((78105926513671875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 217403477159675674594424956871351562128976594514041872587758698898624197128301134695606163112617315668883005695706274528416152715029332255624851440268643823101958798354415616 rfl
  have hBridge18 : (rup q11EdgeS000G015082P07AtanPositive.hi) = N3.frac (1703747989011) 1099511627776 := root129_rup_cert (1703747989011 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G015082P07AtanValue.lo = N3.frac (1703747989009) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G015082P07AtanValue.hi = N3.frac (1703747989011) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703747989009 : Int) * 1099511627776 = (1703747989009 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G015082P07AtanPositive.lo) = q11EdgeS000G015082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703747989011 : Int) * 1099511627776 = (1703747989011 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G015082P07AtanPositive.hi) = q11EdgeS000G015082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G015082P07 : EV := ⟨⟨((-1012970867249 : Rat) / 1099511627776), ((-506485433623 : Rat) / 549755813888)⟩, ⟨((17035348475 : Rat) / 68719476736), ((272565575601 : Rat) / 1099511627776)⟩, ⟨((1703747989009 : Rat) / 1099511627776), ((1703747989011 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G015082P07AtU_exact : edge q11EdgeS000G015082P07U q11EdgeS000G015082Y = q11EdgeS000G015082P07 := by
  refine q11Edge082_exact q11EdgeS000G015082P07U q11EdgeS000G015082Y q11EdgeS000G015082P07LogArgument q11EdgeS000G015082P07AtanArgument q11EdgeS000G015082P07LogValue q11EdgeS000G015082P07AtanValue q11EdgeS000G015082P07
    q11EdgeS000G015082P07LogArgument_exact q11EdgeS000G015082P07AtanArgument_exact q11EdgeS000G015082P07LogValue_exact q11EdgeS000G015082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G015082P07U = N3.frac (800762347074801560963) (625088341377978700625) := rfl
  have hBridge5 : q11EdgeS000G015082Y = N3.frac (27225606190000000) (1000141346204765921) := rfl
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
  have hInt17 : 0 < (625088341377978700625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625088341377978700624 rfl
  have hInt18 : (0 : Int) * 625088341377978700625 ≤ (800762347074801560963 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 800762347074801560963 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G015082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000141346204765921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000141346204765920 rfl
  have hInt22 : (0 : Int) * 1000141346204765921 ≤ (27225606190000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27225606190000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G015082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G015082P07LogValue.lo = N3.frac (17035348475) (34359738368) := rfl
  have hBridge25 : q11EdgeS000G015082P07LogValue.hi = N3.frac (272565575601) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (17035348475 : Int) * (68719476736 : Int) = (17035348475 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P07LogValue.lo) = N3.frac (17035348475) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (272565575601 : Int) * (1099511627776 : Int) = (272565575601 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P07LogValue.hi) = N3.frac (272565575601) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G015082P07AtanValue.lo = N3.frac (1703747989009) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G015082P07AtanValue.hi = N3.frac (1703747989011) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((17035348475 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-51684128261 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P07LogValue.lo) - (1 : Rat)) = N3.frac (-51684128261) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625088341377978700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (42955743733268833500303196160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (800762347074801560963 : Int) * (-51684128261 : Int) * (42955743733268833500303196160000 : Int) = (-41386703852793442037934702675343 : Int) * 625088341377978700625 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS000G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P07LogValue.lo) - (1 : Rat))) = N3.frac (-41386703852793442037934702675343) (42955743733268833500303196160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (27225606190000000 : Int) * (1703747989009 : Int) * (8591148746653766700060639232 : Int) = (362387279654402205982109375 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G015082Y * q11EdgeS000G015082P07AtanValue.lo) = N3.frac (362387279654402205982109375) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (42955743733268833500303196160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (42955743733268833500303196160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-41386703852793442037934702675343 : Int) * 8591148746653766700060639232 + (362387279654402205982109375 : Int) * 42955743733268833500303196160000) * (42955743733268833500303196160000 : Int) = (-39574767454521431008024155800343 : Int) * 42955743733268833500303196160000 * 8591148746653766700060639232 := rfl
  have hBridge57 : ((q11EdgeS000G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P07AtanValue.lo)) = N3.frac (-39574767454521431008024155800343) (42955743733268833500303196160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((272565575601 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-826946052175 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P07LogValue.hi) - (1 : Rat)) = N3.frac (-826946052175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625088341377978700625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (272194811775168845942515302400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (800762347074801560963 : Int) * (-826946052175 : Int) * (272194811775168845942515302400 : Int) = (-262252380849067053568269481681 : Int) * 625088341377978700625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P07LogValue.hi) - (1 : Rat))) = N3.frac (-262252380849067053568269481681) (272194811775168845942515302400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000141346204765921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (27225606190000000 : Int) * (1703747989011 : Int) * (8591148746653766700060639232 : Int) = (362387279654827606078828125 : Int) * 1000141346204765921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G015082Y * q11EdgeS000G015082P07AtanValue.hi) = N3.frac (362387279654827606078828125) (8591148746653766700060639232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (272194811775168845942515302400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591148746653766700060639232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (27491675989292053440194045542400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-262252380849067053568269481681 : Int) * 8591148746653766700060639232 + (362387279654827606078828125 : Int) * 272194811775168845942515302400) * (27491675989292053440194045542400 : Int) = (-25327851170860324070942967649781 : Int) * 272194811775168845942515302400 * 8591148746653766700060639232 := rfl
  have hBridge77 : ((q11EdgeS000G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P07AtanValue.hi)) = N3.frac (-25327851170860324070942967649781) (27491675989292053440194045542400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (42955743733268833500303196160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-1012970867249 : Int) * 42955743733268833500303196160000 ≤ (-39574767454521431008024155800343 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 37600545755192857078402574712832 rfl
  have hInt80 : (-39574767454521431008024155800343 : Int) * 1099511627776 < ((-1012970867249 : Int)+1) * 42955743733268833500303196160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5355197978075976421900621447167 rfl
  have hBridge81 : (rdn ((q11EdgeS000G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P07AtanValue.lo))) = N3.frac (-1012970867249) 1099511627776 := root129_rdn_cert (-1012970867249 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (27491675989292053440194045542400 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-1012970867246 : Int)-1) * 27491675989292053440194045542400 < (-25327851170860324070942967649781 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5795641301454897179526109855743 rfl
  have hInt84 : (-25327851170860324070942967649781 : Int) * 1099511627776 ≤ (-1012970867246 : Int) * 27491675989292053440194045542400 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21696034687837156260667935686656 rfl
  have hBridge85 : (rup ((q11EdgeS000G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P07AtanValue.hi))) = N3.frac (-1012970867246) 1099511627776 := root129_rup_cert (-1012970867246 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G015082P07.g.lo = N3.frac (-1012970867249) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-1012970867249 : Int) * 1099511627776 = (-1012970867249 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P07AtanValue.lo))) = q11EdgeS000G015082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G015082P07.g.hi = N3.frac (-506485433623) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-1012970867246 : Int) * 549755813888 = (-506485433623 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G015082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS000G015082Y * q11EdgeS000G015082P07AtanValue.hi))) = q11EdgeS000G015082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G015082P07.l.lo = N3.frac (17035348475) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (17035348475 : Int) * 68719476736 = (17035348475 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P07LogValue.lo) = q11EdgeS000G015082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G015082P07.l.hi = N3.frac (272565575601) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (272565575601 : Int) * 1099511627776 = (272565575601 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G015082P07LogValue.hi) = q11EdgeS000G015082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G015082P07.a.lo = N3.frac (1703747989009) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1703747989009 : Int) * 1099511627776 = (1703747989009 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G015082P07AtanValue.lo = q11EdgeS000G015082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G015082P07.a.hi = N3.frac (1703747989011) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1703747989011 : Int) * 1099511627776 = (1703747989011 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G015082P07AtanValue.hi = q11EdgeS000G015082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G015082P07_exact : edge (q11EdgeS000G015082X - pinnedEdge 7) q11EdgeS000G015082Y = q11EdgeS000G015082P07 := by
  rw [q11EdgeS000G015082P07U_exact]
  exact q11EdgeS000G015082P07AtU_exact

end Li2Lean.P0.Q11Data
end
