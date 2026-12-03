/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G000.Coordinates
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
def q11EdgeS001G000082F00U : Rat := ((3633422181453984043941 : Rat) / 1251206922395609045000)
def q11EdgeS001G000082F00LogArgument : Rat := ((13209668275850344892462342622795023818811481 : Rat) / 1565518762650691635176125496485812025000000)
def q11EdgeS001G000082F00AtanArgument : Rat := ((1211140727151328014647 : Rat) / 29648921975000000000)
theorem q11EdgeS001G000082F00U_exact : q11EdgeS001G000082X + frequencyEdge 0 = q11EdgeS001G000082F00U := by
  have hBridge1 : q11EdgeS001G000082X = N3.frac (3007818720256179521441) (1251206922395609045000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007818720256179521441 : Int) * 2 + (1 : Int) * 1251206922395609045000) * (1251206922395609045000 : Int) = (3633422181453984043941 : Int) * 1251206922395609045000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G000082X + frequencyEdge 0) = N3.frac (3633422181453984043941) (1251206922395609045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G000082F00U = N3.frac (3633422181453984043941) (1251206922395609045000) := rfl
  have hInt9 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3633422181453984043941 : Int) * 1251206922395609045000 = (3633422181453984043941 : Int) * 1251206922395609045000 := rfl
  have hBridge12 : (q11EdgeS001G000082X + frequencyEdge 0) = q11EdgeS001G000082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G000082F00LogArgument_exact : q11EdgeS001G000082F00U ^ 2 + q11EdgeS001G000082Y ^ 2 = q11EdgeS001G000082F00LogArgument := by
  have hBridge1 : q11EdgeS001G000082F00U = N3.frac (3633422181453984043941) (1251206922395609045000) := rfl
  have hInt2 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3633422181453984043941 : Int) * (3633422181453984043941 : Int) * (1565518762650691635176125496485812025000000 : Int) = (13201756748681828151356717622795023818811481 : Int) * 1251206922395609045000 * 1251206922395609045000 := rfl
  have hBridge6 : (q11EdgeS001G000082F00U * q11EdgeS001G000082F00U) = N3.frac (13201756748681828151356717622795023818811481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00U ^ 2) = (q11EdgeS001G000082F00U * q11EdgeS001G000082F00U) := pow_two q11EdgeS001G000082F00U
  have hBridge8 : (q11EdgeS001G000082F00U ^ 2) = N3.frac (13201756748681828151356717622795023818811481) (1565518762650691635176125496485812025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt10 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17789353185000000 : Int) * (17789353185000000 : Int) * (62620750506027665407045019859432481 : Int) = (316461086740669644225000000000000 : Int) * 250241384479121809 * 250241384479121809 := rfl
  have hBridge14 : (q11EdgeS001G000082Y * q11EdgeS001G000082Y) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G000082Y ^ 2) = (q11EdgeS001G000082Y * q11EdgeS001G000082Y) := pow_two q11EdgeS001G000082Y
  have hBridge16 : (q11EdgeS001G000082Y ^ 2) = N3.frac (316461086740669644225000000000000) (62620750506027665407045019859432481) := hBridge15.trans hBridge14
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62620750506027665407045019859432481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((13201756748681828151356717622795023818811481 : Int) * 62620750506027665407045019859432481 + (316461086740669644225000000000000 : Int) * 1565518762650691635176125496485812025000000) * (1565518762650691635176125496485812025000000 : Int) = (13209668275850344892462342622795023818811481 : Int) * 1565518762650691635176125496485812025000000 * 62620750506027665407045019859432481 := rfl
  have hBridge21 : ((q11EdgeS001G000082F00U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = N3.frac (13209668275850344892462342622795023818811481) (1565518762650691635176125496485812025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G000082F00LogArgument = N3.frac (13209668275850344892462342622795023818811481) (1565518762650691635176125496485812025000000) := rfl
  have hInt23 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13209668275850344892462342622795023818811481 : Int) * 1565518762650691635176125496485812025000000 = (13209668275850344892462342622795023818811481 : Int) * 1565518762650691635176125496485812025000000 := rfl
  have hBridge26 : ((q11EdgeS001G000082F00U ^ 2) + (q11EdgeS001G000082Y ^ 2)) = q11EdgeS001G000082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G000082F00AtanArgument_exact : q11EdgeS001G000082F00U / q11EdgeS001G000082Y = q11EdgeS001G000082F00AtanArgument := by
  have hBridge1 : q11EdgeS001G000082F00U = N3.frac (3633422181453984043941) (1251206922395609045000) := rfl
  have hBridge2 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
  have hInt3 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (17789353185000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3633422181453984043941 : Int) * 250241384479121809 * (29648921975000000000 : Int) = (1211140727151328014647 : Int) * 1251206922395609045000 * (17789353185000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G000082F00U / q11EdgeS001G000082Y) = N3.frac (1211140727151328014647) (29648921975000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G000082F00AtanArgument = N3.frac (1211140727151328014647) (29648921975000000000) := rfl
  have hInt10 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1211140727151328014647 : Int) * 29648921975000000000 = (1211140727151328014647 : Int) * 29648921975000000000 := rfl
  have hBridge13 : (q11EdgeS001G000082F00U / q11EdgeS001G000082Y) = q11EdgeS001G000082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G000082F00LogK : Int := 3
def q11EdgeS001G000082F00LogDown : Rat := ((1159694170941 : Rat) / 1099511627776)
def q11EdgeS001G000082F00LogUp : Rat := ((579847085471 : Rat) / 549755813888)
def q11EdgeS001G000082F00LogY : Rat := ((60182543165 : Rat) / 2259205798717)
theorem q11EdgeS001G000082F00LogK_exact : logRed q11EdgeS001G000082F00LogArgument = q11EdgeS001G000082F00LogK := by
  have hBridge1 : q11EdgeS001G000082F00LogArgument = N3.frac (13209668275850344892462342622795023818811481) (1565518762650691635176125496485812025000000) := rfl
  have hInt2 : (1565518762650691635176125496485812025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12707314639936431480942077736886576546921 : Int) * 13209668275850344892462342622795023818811481 + (-107222867636668990608185579852916870084290 : Int) * 1565518762650691635176125496485812025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G000082F00LogArgument.num = (13209668275850344892462342622795023818811481 : Int) ∧ q11EdgeS001G000082F00LogArgument.den = (1565518762650691635176125496485812025000000 : Nat) := N3.canonical hInt2 (12707314639936431480942077736886576546921) (-107222867636668990608185579852916870084290) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 13209668275850344892462342622795023818811481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (13209668275850344892462342622795023818811481 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 13209668275850344892462342622795023818811481 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1565518762650691635176125496485812025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1565518762650691635176125496485812025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1565518762650691635176125496485812025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12524150101205533081409003971886496200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13209668275850344892462342622795023818811481 : Int) * 1 * (12524150101205533081409003971886496200000000 : Int) = (13209668275850344892462342622795023818811481 : Int) * 1565518762650691635176125496485812025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS001G000082F00LogArgument / pow2z (3 : Int)) = N3.frac (13209668275850344892462342622795023818811481) (12524150101205533081409003971886496200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12524150101205533081409003971886496200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12524150101205533081409003971886496199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (13209668275850344892462342622795023818811481 : Int) * 3 ≤ (4 : Int) * 12524150101205533081409003971886496200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10467595577271097648248988019160913343565557 rfl
  have hBridge42 : (q11EdgeS001G000082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12524150101205533081409003971886496200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12524150101205533081409003971886496199999999 rfl
  have hInt45 : (2 : Int) * 12524150101205533081409003971886496200000000 ≤ (13209668275850344892462342622795023818811481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14580704625139968514569019924612079056434443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G000082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 140 = 3 := rfl
  have he : (Nat.log2 q11EdgeS001G000082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G000082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 13209668275850344892462342622795023818811481 : Int) - (Nat.log2 1565518762650691635176125496485812025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G000082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS001G000082F00LogDown_exact : rdn (q11EdgeS001G000082F00LogArgument / pow2z q11EdgeS001G000082F00LogK) = q11EdgeS001G000082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G000082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G000082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F00LogArgument = N3.frac (13209668275850344892462342622795023818811481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12524150101205533081409003971886496200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13209668275850344892462342622795023818811481 : Int) * 1 * (12524150101205533081409003971886496200000000 : Int) = (13209668275850344892462342622795023818811481 : Int) * 1565518762650691635176125496485812025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F00LogArgument / pow2z q11EdgeS001G000082F00LogK) = N3.frac (13209668275850344892462342622795023818811481) (12524150101205533081409003971886496200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12524150101205533081409003971886496200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159694170941 : Int) * 12524150101205533081409003971886496200000000 ≤ (13209668275850344892462342622795023818811481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3008171795714088662095519401756239787296256 rfl
  have hInt18 : (13209668275850344892462342622795023818811481 : Int) * 1099511627776 < ((1159694170941 : Int)+1) * 12524150101205533081409003971886496200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9515978305491444419313484570130256412703743 rfl
  have hBridge19 : (rdn (q11EdgeS001G000082F00LogArgument / pow2z q11EdgeS001G000082F00LogK)) = N3.frac (1159694170941) 1099511627776 := root129_rdn_cert (1159694170941 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082F00LogDown = N3.frac (1159694170941) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159694170941 : Int) * 1099511627776 = (1159694170941 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G000082F00LogArgument / pow2z q11EdgeS001G000082F00LogK)) = q11EdgeS001G000082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082F00LogUp_exact : rup (q11EdgeS001G000082F00LogArgument / pow2z q11EdgeS001G000082F00LogK) = q11EdgeS001G000082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G000082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G000082F00LogK]
  have hBridge8 : pow2z q11EdgeS001G000082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F00LogArgument = N3.frac (13209668275850344892462342622795023818811481) (1565518762650691635176125496485812025000000) := rfl
  have hInt10 : (1565518762650691635176125496485812025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12524150101205533081409003971886496200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13209668275850344892462342622795023818811481 : Int) * 1 * (12524150101205533081409003971886496200000000 : Int) = (13209668275850344892462342622795023818811481 : Int) * 1565518762650691635176125496485812025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F00LogArgument / pow2z q11EdgeS001G000082F00LogK) = N3.frac (13209668275850344892462342622795023818811481) (12524150101205533081409003971886496200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12524150101205533081409003971886496200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159694170942 : Int)-1) * 12524150101205533081409003971886496200000000 < (13209668275850344892462342622795023818811481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3008171795714088662095519401756239787296255 rfl
  have hInt18 : (13209668275850344892462342622795023818811481 : Int) * 1099511627776 ≤ (1159694170942 : Int) * 12524150101205533081409003971886496200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9515978305491444419313484570130256412703744 rfl
  have hBridge19 : (rup (q11EdgeS001G000082F00LogArgument / pow2z q11EdgeS001G000082F00LogK)) = N3.frac (1159694170942) 1099511627776 := root129_rup_cert (1159694170942 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G000082F00LogUp = N3.frac (579847085471) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159694170942 : Int) * 549755813888 = (579847085471 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G000082F00LogArgument / pow2z q11EdgeS001G000082F00LogK)) = q11EdgeS001G000082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G000082F00LogY_exact : logCoordinate q11EdgeS001G000082F00LogDown = q11EdgeS001G000082F00LogY := by
  have hBridge1 : q11EdgeS001G000082F00LogDown = N3.frac (1159694170941) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1159694170941 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (60182543165 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G000082F00LogDown - (1 : Rat)) = N3.frac (60182543165) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1159694170941 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2259205798717 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G000082F00LogDown + (1 : Rat)) = N3.frac (2259205798717) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60182543165 : Int) * 1099511627776 * (2259205798717 : Int) = (60182543165 : Int) * 1099511627776 * (2259205798717 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G000082F00LogDown - (1 : Rat)) / (q11EdgeS001G000082F00LogDown + (1 : Rat))) = N3.frac (60182543165) (2259205798717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G000082F00LogDown = ((q11EdgeS001G000082F00LogDown - (1 : Rat)) / (q11EdgeS001G000082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G000082F00LogDown = N3.frac (60182543165) (2259205798717) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hInt23 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60182543165 : Int) * 2259205798717 = (60182543165 : Int) * 2259205798717 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G000082F00LogDown = q11EdgeS001G000082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G000082F00LogH0 : Rat := ((343001402528865227391636593489746360996323900762818215636766893458286455793736343104658495180979196875248323372885719777367876 : Rat) / 342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451)
def q11EdgeS001G000082F00LogH1 : Rat := ((22405016025086403920690887133901912562057603284733852641061331156758692514447087816854090890769179873 : Rat) / 67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859)
def q11EdgeS001G000082F00LogH2 : Rat := ((13170132920075033776823098172261863060157190312532574423894721256258664273056 : Rat) / 65817284995979600231937651721319390333669381282045543259916964237406550469655)
def q11EdgeS001G000082F00LogH3 : Rat := ((368638002869619320070321676742082844368198960675497 : Rat) / 2579041739795564464126624078804034156913965788996179)
def q11EdgeS001G000082F00LogH4 : Rat := ((56176716697037960901262004 : Rat) / 505297073254695273965762811)
def q11EdgeS001G000082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082F00LogP1 : Rat := ((3621938501807088217225 : Rat) / 5104010840956517918846089)
def q11EdgeS001G000082F00LogP2 : Rat := ((13118438510872574776992749149833428786700625 : Rat) / 26050926664601661253804283624283173302161270595921)
def q11EdgeS001G000082F00LogP3 : Rat := ((47514177526118222840307457299525293317483406893430327221043265625 : Rat) / 132964212113090101478661922669332101684180568246556653050337301489710202969)
def q11EdgeS001G000082F00LogP4 : Rat := ((172093428963544657215474071617333170472657849678366994916062899515537525882873375390625 : Rat) / 678650780084453835295213363674843497123566008690674169100160585711746881253758922807392714461838241)
def q11EdgeS001G000082F00LogP5 : Rat := ((623311816271065498179897429866761050224161234515582320198474736669105456791422592787526168657562719228515625 : Rat) / 3463840938774650122616000214883831307661319638315492173001367078184654551225824777559760568281008775875122539120404493489449)
def q11EdgeS001G000082F00LogP6 : Rat := ((2257597065983478002720006925742589046978607901034164667347902081509385634564515073235694471890317536275880725843344028164306640625 : Rat) / 17679481702854816469010005776719410521657034422745420247776038773800884257053427613307533136967211117773163538694979873240586533059376229939176414961)
theorem q11EdgeS001G000082F00LogH6_exact : hsum (q11EdgeS001G000082F00LogY ^ 2) 6 0 = q11EdgeS001G000082F00LogH6 := by
  have hBridge1 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hInt2 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60182543165 : Int) * (60182543165 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 2259205798717 * 2259205798717 := rfl
  have hBridge6 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00LogY ^ 2) = (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) := pow_two q11EdgeS001G000082F00LogY
  have hBridge8 : (q11EdgeS001G000082F00LogY ^ 2) = N3.frac (3621938501807088217225) (5104010840956517918846089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G000082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G000082F00LogH5_exact : hsum (q11EdgeS001G000082F00LogY ^ 2) 5 1 = q11EdgeS001G000082F00LogH5 := by
  have hBridge1 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hInt2 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60182543165 : Int) * (60182543165 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 2259205798717 * 2259205798717 := rfl
  have hBridge6 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00LogY ^ 2) = (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) := pow_two q11EdgeS001G000082F00LogY
  have hBridge8 : (q11EdgeS001G000082F00LogY ^ 2) = N3.frac (3621938501807088217225) (5104010840956517918846089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3621938501807088217225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5104010840956517918846089 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH6)) = q11EdgeS001G000082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F00LogY ^ 2) 5 0 q11EdgeS001G000082F00LogH6 q11EdgeS001G000082F00LogH5 q11EdgeS001G000082F00LogH6_exact hBridge32
theorem q11EdgeS001G000082F00LogH4_exact : hsum (q11EdgeS001G000082F00LogY ^ 2) 4 2 = q11EdgeS001G000082F00LogH4 := by
  have hBridge1 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hInt2 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60182543165 : Int) * (60182543165 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 2259205798717 * 2259205798717 := rfl
  have hBridge6 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00LogY ^ 2) = (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) := pow_two q11EdgeS001G000082F00LogY
  have hBridge8 : (q11EdgeS001G000082F00LogY ^ 2) = N3.frac (3621938501807088217225) (5104010840956517918846089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F00LogH4 = N3.frac (56176716697037960901262004) (505297073254695273965762811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56144119250521697107306979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3621938501807088217225 : Int) * (1 : Int) * (56144119250521697107306979 : Int) = (3621938501807088217225 : Int) * 5104010840956517918846089 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH5) = N3.frac (3621938501807088217225) (56144119250521697107306979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56144119250521697107306979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505297073254695273965762811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56144119250521697107306979 + (3621938501807088217225 : Int) * 9) * (505297073254695273965762811 : Int) = (56176716697037960901262004 : Int) * 9 * 56144119250521697107306979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH5)) = N3.frac (56176716697037960901262004) (505297073254695273965762811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505297073254695273965762811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505297073254695273965762811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (56176716697037960901262004 : Int) * 505297073254695273965762811 = (56176716697037960901262004 : Int) * 505297073254695273965762811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH5)) = q11EdgeS001G000082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F00LogY ^ 2) 4 1 q11EdgeS001G000082F00LogH5 q11EdgeS001G000082F00LogH4 q11EdgeS001G000082F00LogH5_exact hBridge32
theorem q11EdgeS001G000082F00LogH3_exact : hsum (q11EdgeS001G000082F00LogY ^ 2) 3 3 = q11EdgeS001G000082F00LogH3 := by
  have hBridge1 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hInt2 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60182543165 : Int) * (60182543165 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 2259205798717 * 2259205798717 := rfl
  have hBridge6 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00LogY ^ 2) = (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) := pow_two q11EdgeS001G000082F00LogY
  have hBridge8 : (q11EdgeS001G000082F00LogY ^ 2) = N3.frac (3621938501807088217225) (5104010840956517918846089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F00LogH3 = N3.frac (368638002869619320070321676742082844368198960675497) (2579041739795564464126624078804034156913965788996179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F00LogH4 = N3.frac (56176716697037960901262004) (505297073254695273965762811) := rfl
  have hInt19 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505297073254695273965762811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2579041739795564464126624078804034156913965788996179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3621938501807088217225 : Int) * (56176716697037960901262004 : Int) * (2579041739795564464126624078804034156913965788996179 : Int) = (203468613110110909375379770077964809060990818900 : Int) * 5104010840956517918846089 * 505297073254695273965762811 := rfl
  have hBridge23 : ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH4) = N3.frac (203468613110110909375379770077964809060990818900) (2579041739795564464126624078804034156913965788996179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2579041739795564464126624078804034156913965788996179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2579041739795564464126624078804034156913965788996179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2579041739795564464126624078804034156913965788996179 + (203468613110110909375379770077964809060990818900 : Int) * 7) * (2579041739795564464126624078804034156913965788996179 : Int) = (368638002869619320070321676742082844368198960675497 : Int) * 7 * 2579041739795564464126624078804034156913965788996179 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH4)) = N3.frac (368638002869619320070321676742082844368198960675497) (2579041739795564464126624078804034156913965788996179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2579041739795564464126624078804034156913965788996179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2579041739795564464126624078804034156913965788996179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (368638002869619320070321676742082844368198960675497 : Int) * 2579041739795564464126624078804034156913965788996179 = (368638002869619320070321676742082844368198960675497 : Int) * 2579041739795564464126624078804034156913965788996179 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH4)) = q11EdgeS001G000082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F00LogY ^ 2) 3 2 q11EdgeS001G000082F00LogH4 q11EdgeS001G000082F00LogH3 q11EdgeS001G000082F00LogH4_exact hBridge32
theorem q11EdgeS001G000082F00LogH2_exact : hsum (q11EdgeS001G000082F00LogY ^ 2) 2 4 = q11EdgeS001G000082F00LogH2 := by
  have hBridge1 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hInt2 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60182543165 : Int) * (60182543165 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 2259205798717 * 2259205798717 := rfl
  have hBridge6 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00LogY ^ 2) = (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) := pow_two q11EdgeS001G000082F00LogY
  have hBridge8 : (q11EdgeS001G000082F00LogY ^ 2) = N3.frac (3621938501807088217225) (5104010840956517918846089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F00LogH2 = N3.frac (13170132920075033776823098172261863060157190312532574423894721256258664273056) (65817284995979600231937651721319390333669381282045543259916964237406550469655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F00LogH3 = N3.frac (368638002869619320070321676742082844368198960675497) (2579041739795564464126624078804034156913965788996179) := rfl
  have hInt19 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2579041739795564464126624078804034156913965788996179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13163456999195920046387530344263878066733876256409108651983392847481310093931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3621938501807088217225 : Int) * (368638002869619320070321676742082844368198960675497 : Int) * (13163456999195920046387530344263878066733876256409108651983392847481310093931 : Int) = (1335184175822746087113565599596998684662811224693154382265681755470835825 : Int) * 5104010840956517918846089 * 2579041739795564464126624078804034156913965788996179 := rfl
  have hBridge23 : ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH3) = N3.frac (1335184175822746087113565599596998684662811224693154382265681755470835825) (13163456999195920046387530344263878066733876256409108651983392847481310093931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13163456999195920046387530344263878066733876256409108651983392847481310093931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65817284995979600231937651721319390333669381282045543259916964237406550469655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13163456999195920046387530344263878066733876256409108651983392847481310093931 + (1335184175822746087113565599596998684662811224693154382265681755470835825 : Int) * 5) * (65817284995979600231937651721319390333669381282045543259916964237406550469655 : Int) = (13170132920075033776823098172261863060157190312532574423894721256258664273056 : Int) * 5 * 13163456999195920046387530344263878066733876256409108651983392847481310093931 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH3)) = N3.frac (13170132920075033776823098172261863060157190312532574423894721256258664273056) (65817284995979600231937651721319390333669381282045543259916964237406550469655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65817284995979600231937651721319390333669381282045543259916964237406550469655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65817284995979600231937651721319390333669381282045543259916964237406550469655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13170132920075033776823098172261863060157190312532574423894721256258664273056 : Int) * 65817284995979600231937651721319390333669381282045543259916964237406550469655 = (13170132920075033776823098172261863060157190312532574423894721256258664273056 : Int) * 65817284995979600231937651721319390333669381282045543259916964237406550469655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH3)) = q11EdgeS001G000082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F00LogY ^ 2) 2 3 q11EdgeS001G000082F00LogH3 q11EdgeS001G000082F00LogH2 q11EdgeS001G000082F00LogH3_exact hBridge32
theorem q11EdgeS001G000082F00LogH1_exact : hsum (q11EdgeS001G000082F00LogY ^ 2) 1 5 = q11EdgeS001G000082F00LogH1 := by
  have hBridge1 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hInt2 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60182543165 : Int) * (60182543165 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 2259205798717 * 2259205798717 := rfl
  have hBridge6 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00LogY ^ 2) = (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) := pow_two q11EdgeS001G000082F00LogY
  have hBridge8 : (q11EdgeS001G000082F00LogY ^ 2) = N3.frac (3621938501807088217225) (5104010840956517918846089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F00LogH1 = N3.frac (22405016025086403920690887133901912562057603284733852641061331156758692514447087816854090890769179873) (67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F00LogH2 = N3.frac (13170132920075033776823098172261863060157190312532574423894721256258664273056) (65817284995979600231937651721319390333669381282045543259916964237406550469655) := rfl
  have hInt19 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65817284995979600231937651721319390333669381282045543259916964237406550469655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3621938501807088217225 : Int) * (13170132920075033776823098172261863060157190312532574423894721256258664273056 : Int) * (67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859 : Int) = (9540282299427355948846132632077156979924997941605060756031828271045433073043364210131313528517920 : Int) * 5104010840956517918846089 * 65817284995979600231937651721319390333669381282045543259916964237406550469655 := rfl
  have hBridge23 : ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH2) = N3.frac (9540282299427355948846132632077156979924997941605060756031828271045433073043364210131313528517920) (67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859 + (9540282299427355948846132632077156979924997941605060756031828271045433073043364210131313528517920 : Int) * 3) * (67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859 : Int) = (22405016025086403920690887133901912562057603284733852641061331156758692514447087816854090890769179873 : Int) * 3 * 67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH2)) = N3.frac (22405016025086403920690887133901912562057603284733852641061331156758692514447087816854090890769179873) (67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22405016025086403920690887133901912562057603284733852641061331156758692514447087816854090890769179873 : Int) * 67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859 = (22405016025086403920690887133901912562057603284733852641061331156758692514447087816854090890769179873 : Int) * 67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH2)) = q11EdgeS001G000082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F00LogY ^ 2) 1 4 q11EdgeS001G000082F00LogH2 q11EdgeS001G000082F00LogH1 q11EdgeS001G000082F00LogH2_exact hBridge32
theorem q11EdgeS001G000082F00LogH0_exact : hsum (q11EdgeS001G000082F00LogY ^ 2) 0 6 = q11EdgeS001G000082F00LogH0 := by
  have hBridge1 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hInt2 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (60182543165 : Int) * (60182543165 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 2259205798717 * 2259205798717 := rfl
  have hBridge6 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00LogY ^ 2) = (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) := pow_two q11EdgeS001G000082F00LogY
  have hBridge8 : (q11EdgeS001G000082F00LogY ^ 2) = N3.frac (3621938501807088217225) (5104010840956517918846089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G000082F00LogH0 = N3.frac (343001402528865227391636593489746360996323900762818215636766893458286455793736343104658495180979196875248323372885719777367876) (342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G000082F00LogH1 = N3.frac (22405016025086403920690887133901912562057603284733852641061331156758692514447087816854090890769179873) (67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859) := rfl
  have hInt19 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3621938501807088217225 : Int) * (22405016025086403920690887133901912562057603284733852641061331156758692514447087816854090890769179873 : Int) * (342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451 : Int) = (81149590174865252652572216247061537853256569584490509631552718005655222379690126242198921159328063611191999965674921912425 : Int) * 5104010840956517918846089 * 67186427228360929694226123003809506215233034860376742740915897985462941244122133357931878731721985859 := rfl
  have hBridge23 : ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH1) = N3.frac (81149590174865252652572216247061537853256569584490509631552718005655222379690126242198921159328063611191999965674921912425) (342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451 + (81149590174865252652572216247061537853256569584490509631552718005655222379690126242198921159328063611191999965674921912425 : Int) * 1) * (342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451 : Int) = (343001402528865227391636593489746360996323900762818215636766893458286455793736343104658495180979196875248323372885719777367876 : Int) * 1 * 342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH1)) = N3.frac (343001402528865227391636593489746360996323900762818215636766893458286455793736343104658495180979196875248323372885719777367876) (342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (343001402528865227391636593489746360996323900762818215636766893458286455793736343104658495180979196875248323372885719777367876 : Int) * 342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451 = (343001402528865227391636593489746360996323900762818215636766893458286455793736343104658495180979196875248323372885719777367876 : Int) * 342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G000082F00LogY ^ 2) * q11EdgeS001G000082F00LogH1)) = q11EdgeS001G000082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G000082F00LogY ^ 2) 0 5 q11EdgeS001G000082F00LogH1 q11EdgeS001G000082F00LogH0 q11EdgeS001G000082F00LogH1_exact hBridge32
theorem q11EdgeS001G000082F00LogP0_exact : (q11EdgeS001G000082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G000082F00LogP0 := by
  have hBridge1 : q11EdgeS001G000082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G000082F00LogP1_exact : (q11EdgeS001G000082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G000082F00LogP1 := by
  have hBridge1 : q11EdgeS001G000082F00LogP1 = N3.frac (3621938501807088217225) (5104010840956517918846089) := rfl
  have hBridge2 : q11EdgeS001G000082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hInt4 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60182543165 : Int) * (60182543165 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 2259205798717 * 2259205798717 := rfl
  have hBridge8 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F00LogY ^ 2) = (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) := pow_two q11EdgeS001G000082F00LogY
  have hBridge10 : (q11EdgeS001G000082F00LogY ^ 2) = N3.frac (3621938501807088217225) (5104010840956517918846089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3621938501807088217225 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 1 * 5104010840956517918846089 := rfl
  have hBridge15 : (q11EdgeS001G000082F00LogP0 * (q11EdgeS001G000082F00LogY ^ 2)) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3621938501807088217225 : Int) * 5104010840956517918846089 = (3621938501807088217225 : Int) * 5104010840956517918846089 := rfl
  have hBridge19 : (q11EdgeS001G000082F00LogP0 * (q11EdgeS001G000082F00LogY ^ 2)) = q11EdgeS001G000082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F00LogY ^ 2) 0 q11EdgeS001G000082F00LogP0 q11EdgeS001G000082F00LogP1 q11EdgeS001G000082F00LogP0_exact hBridge19
theorem q11EdgeS001G000082F00LogP2_exact : (q11EdgeS001G000082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G000082F00LogP2 := by
  have hBridge1 : q11EdgeS001G000082F00LogP2 = N3.frac (13118438510872574776992749149833428786700625) (26050926664601661253804283624283173302161270595921) := rfl
  have hBridge2 : q11EdgeS001G000082F00LogP1 = N3.frac (3621938501807088217225) (5104010840956517918846089) := rfl
  have hBridge3 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hInt4 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60182543165 : Int) * (60182543165 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 2259205798717 * 2259205798717 := rfl
  have hBridge8 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F00LogY ^ 2) = (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) := pow_two q11EdgeS001G000082F00LogY
  have hBridge10 : (q11EdgeS001G000082F00LogY ^ 2) = N3.frac (3621938501807088217225) (5104010840956517918846089) := hBridge9.trans hBridge8
  have hInt11 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (26050926664601661253804283624283173302161270595921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3621938501807088217225 : Int) * (3621938501807088217225 : Int) * (26050926664601661253804283624283173302161270595921 : Int) = (13118438510872574776992749149833428786700625 : Int) * 5104010840956517918846089 * 5104010840956517918846089 := rfl
  have hBridge15 : (q11EdgeS001G000082F00LogP1 * (q11EdgeS001G000082F00LogY ^ 2)) = N3.frac (13118438510872574776992749149833428786700625) (26050926664601661253804283624283173302161270595921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (26050926664601661253804283624283173302161270595921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (26050926664601661253804283624283173302161270595921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13118438510872574776992749149833428786700625 : Int) * 26050926664601661253804283624283173302161270595921 = (13118438510872574776992749149833428786700625 : Int) * 26050926664601661253804283624283173302161270595921 := rfl
  have hBridge19 : (q11EdgeS001G000082F00LogP1 * (q11EdgeS001G000082F00LogY ^ 2)) = q11EdgeS001G000082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F00LogY ^ 2) 1 q11EdgeS001G000082F00LogP1 q11EdgeS001G000082F00LogP2 q11EdgeS001G000082F00LogP1_exact hBridge19
theorem q11EdgeS001G000082F00LogP3_exact : (q11EdgeS001G000082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G000082F00LogP3 := by
  have hBridge1 : q11EdgeS001G000082F00LogP3 = N3.frac (47514177526118222840307457299525293317483406893430327221043265625) (132964212113090101478661922669332101684180568246556653050337301489710202969) := rfl
  have hBridge2 : q11EdgeS001G000082F00LogP2 = N3.frac (13118438510872574776992749149833428786700625) (26050926664601661253804283624283173302161270595921) := rfl
  have hBridge3 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hInt4 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60182543165 : Int) * (60182543165 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 2259205798717 * 2259205798717 := rfl
  have hBridge8 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F00LogY ^ 2) = (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) := pow_two q11EdgeS001G000082F00LogY
  have hBridge10 : (q11EdgeS001G000082F00LogY ^ 2) = N3.frac (3621938501807088217225) (5104010840956517918846089) := hBridge9.trans hBridge8
  have hInt11 : (26050926664601661253804283624283173302161270595921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (132964212113090101478661922669332101684180568246556653050337301489710202969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13118438510872574776992749149833428786700625 : Int) * (3621938501807088217225 : Int) * (132964212113090101478661922669332101684180568246556653050337301489710202969 : Int) = (47514177526118222840307457299525293317483406893430327221043265625 : Int) * 26050926664601661253804283624283173302161270595921 * 5104010840956517918846089 := rfl
  have hBridge15 : (q11EdgeS001G000082F00LogP2 * (q11EdgeS001G000082F00LogY ^ 2)) = N3.frac (47514177526118222840307457299525293317483406893430327221043265625) (132964212113090101478661922669332101684180568246556653050337301489710202969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (132964212113090101478661922669332101684180568246556653050337301489710202969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (132964212113090101478661922669332101684180568246556653050337301489710202969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47514177526118222840307457299525293317483406893430327221043265625 : Int) * 132964212113090101478661922669332101684180568246556653050337301489710202969 = (47514177526118222840307457299525293317483406893430327221043265625 : Int) * 132964212113090101478661922669332101684180568246556653050337301489710202969 := rfl
  have hBridge19 : (q11EdgeS001G000082F00LogP2 * (q11EdgeS001G000082F00LogY ^ 2)) = q11EdgeS001G000082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F00LogY ^ 2) 2 q11EdgeS001G000082F00LogP2 q11EdgeS001G000082F00LogP3 q11EdgeS001G000082F00LogP2_exact hBridge19
theorem q11EdgeS001G000082F00LogP4_exact : (q11EdgeS001G000082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G000082F00LogP4 := by
  have hBridge1 : q11EdgeS001G000082F00LogP4 = N3.frac (172093428963544657215474071617333170472657849678366994916062899515537525882873375390625) (678650780084453835295213363674843497123566008690674169100160585711746881253758922807392714461838241) := rfl
  have hBridge2 : q11EdgeS001G000082F00LogP3 = N3.frac (47514177526118222840307457299525293317483406893430327221043265625) (132964212113090101478661922669332101684180568246556653050337301489710202969) := rfl
  have hBridge3 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hInt4 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60182543165 : Int) * (60182543165 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 2259205798717 * 2259205798717 := rfl
  have hBridge8 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F00LogY ^ 2) = (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) := pow_two q11EdgeS001G000082F00LogY
  have hBridge10 : (q11EdgeS001G000082F00LogY ^ 2) = N3.frac (3621938501807088217225) (5104010840956517918846089) := hBridge9.trans hBridge8
  have hInt11 : (132964212113090101478661922669332101684180568246556653050337301489710202969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (678650780084453835295213363674843497123566008690674169100160585711746881253758922807392714461838241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47514177526118222840307457299525293317483406893430327221043265625 : Int) * (3621938501807088217225 : Int) * (678650780084453835295213363674843497123566008690674169100160585711746881253758922807392714461838241 : Int) = (172093428963544657215474071617333170472657849678366994916062899515537525882873375390625 : Int) * 132964212113090101478661922669332101684180568246556653050337301489710202969 * 5104010840956517918846089 := rfl
  have hBridge15 : (q11EdgeS001G000082F00LogP3 * (q11EdgeS001G000082F00LogY ^ 2)) = N3.frac (172093428963544657215474071617333170472657849678366994916062899515537525882873375390625) (678650780084453835295213363674843497123566008690674169100160585711746881253758922807392714461838241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (678650780084453835295213363674843497123566008690674169100160585711746881253758922807392714461838241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (678650780084453835295213363674843497123566008690674169100160585711746881253758922807392714461838241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (172093428963544657215474071617333170472657849678366994916062899515537525882873375390625 : Int) * 678650780084453835295213363674843497123566008690674169100160585711746881253758922807392714461838241 = (172093428963544657215474071617333170472657849678366994916062899515537525882873375390625 : Int) * 678650780084453835295213363674843497123566008690674169100160585711746881253758922807392714461838241 := rfl
  have hBridge19 : (q11EdgeS001G000082F00LogP3 * (q11EdgeS001G000082F00LogY ^ 2)) = q11EdgeS001G000082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F00LogY ^ 2) 3 q11EdgeS001G000082F00LogP3 q11EdgeS001G000082F00LogP4 q11EdgeS001G000082F00LogP3_exact hBridge19
theorem q11EdgeS001G000082F00LogP5_exact : (q11EdgeS001G000082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G000082F00LogP5 := by
  have hBridge1 : q11EdgeS001G000082F00LogP5 = N3.frac (623311816271065498179897429866761050224161234515582320198474736669105456791422592787526168657562719228515625) (3463840938774650122616000214883831307661319638315492173001367078184654551225824777559760568281008775875122539120404493489449) := rfl
  have hBridge2 : q11EdgeS001G000082F00LogP4 = N3.frac (172093428963544657215474071617333170472657849678366994916062899515537525882873375390625) (678650780084453835295213363674843497123566008690674169100160585711746881253758922807392714461838241) := rfl
  have hBridge3 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hInt4 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60182543165 : Int) * (60182543165 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 2259205798717 * 2259205798717 := rfl
  have hBridge8 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F00LogY ^ 2) = (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) := pow_two q11EdgeS001G000082F00LogY
  have hBridge10 : (q11EdgeS001G000082F00LogY ^ 2) = N3.frac (3621938501807088217225) (5104010840956517918846089) := hBridge9.trans hBridge8
  have hInt11 : (678650780084453835295213363674843497123566008690674169100160585711746881253758922807392714461838241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3463840938774650122616000214883831307661319638315492173001367078184654551225824777559760568281008775875122539120404493489449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (172093428963544657215474071617333170472657849678366994916062899515537525882873375390625 : Int) * (3621938501807088217225 : Int) * (3463840938774650122616000214883831307661319638315492173001367078184654551225824777559760568281008775875122539120404493489449 : Int) = (623311816271065498179897429866761050224161234515582320198474736669105456791422592787526168657562719228515625 : Int) * 678650780084453835295213363674843497123566008690674169100160585711746881253758922807392714461838241 * 5104010840956517918846089 := rfl
  have hBridge15 : (q11EdgeS001G000082F00LogP4 * (q11EdgeS001G000082F00LogY ^ 2)) = N3.frac (623311816271065498179897429866761050224161234515582320198474736669105456791422592787526168657562719228515625) (3463840938774650122616000214883831307661319638315492173001367078184654551225824777559760568281008775875122539120404493489449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3463840938774650122616000214883831307661319638315492173001367078184654551225824777559760568281008775875122539120404493489449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3463840938774650122616000214883831307661319638315492173001367078184654551225824777559760568281008775875122539120404493489449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (623311816271065498179897429866761050224161234515582320198474736669105456791422592787526168657562719228515625 : Int) * 3463840938774650122616000214883831307661319638315492173001367078184654551225824777559760568281008775875122539120404493489449 = (623311816271065498179897429866761050224161234515582320198474736669105456791422592787526168657562719228515625 : Int) * 3463840938774650122616000214883831307661319638315492173001367078184654551225824777559760568281008775875122539120404493489449 := rfl
  have hBridge19 : (q11EdgeS001G000082F00LogP4 * (q11EdgeS001G000082F00LogY ^ 2)) = q11EdgeS001G000082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F00LogY ^ 2) 4 q11EdgeS001G000082F00LogP4 q11EdgeS001G000082F00LogP5 q11EdgeS001G000082F00LogP4_exact hBridge19
theorem q11EdgeS001G000082F00LogP6_exact : (q11EdgeS001G000082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G000082F00LogP6 := by
  have hBridge1 : q11EdgeS001G000082F00LogP6 = N3.frac (2257597065983478002720006925742589046978607901034164667347902081509385634564515073235694471890317536275880725843344028164306640625) (17679481702854816469010005776719410521657034422745420247776038773800884257053427613307533136967211117773163538694979873240586533059376229939176414961) := rfl
  have hBridge2 : q11EdgeS001G000082F00LogP5 = N3.frac (623311816271065498179897429866761050224161234515582320198474736669105456791422592787526168657562719228515625) (3463840938774650122616000214883831307661319638315492173001367078184654551225824777559760568281008775875122539120404493489449) := rfl
  have hBridge3 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hInt4 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (60182543165 : Int) * (60182543165 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 2259205798717 * 2259205798717 := rfl
  have hBridge8 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F00LogY ^ 2) = (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) := pow_two q11EdgeS001G000082F00LogY
  have hBridge10 : (q11EdgeS001G000082F00LogY ^ 2) = N3.frac (3621938501807088217225) (5104010840956517918846089) := hBridge9.trans hBridge8
  have hInt11 : (3463840938774650122616000214883831307661319638315492173001367078184654551225824777559760568281008775875122539120404493489449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (17679481702854816469010005776719410521657034422745420247776038773800884257053427613307533136967211117773163538694979873240586533059376229939176414961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (623311816271065498179897429866761050224161234515582320198474736669105456791422592787526168657562719228515625 : Int) * (3621938501807088217225 : Int) * (17679481702854816469010005776719410521657034422745420247776038773800884257053427613307533136967211117773163538694979873240586533059376229939176414961 : Int) = (2257597065983478002720006925742589046978607901034164667347902081509385634564515073235694471890317536275880725843344028164306640625 : Int) * 3463840938774650122616000214883831307661319638315492173001367078184654551225824777559760568281008775875122539120404493489449 * 5104010840956517918846089 := rfl
  have hBridge15 : (q11EdgeS001G000082F00LogP5 * (q11EdgeS001G000082F00LogY ^ 2)) = N3.frac (2257597065983478002720006925742589046978607901034164667347902081509385634564515073235694471890317536275880725843344028164306640625) (17679481702854816469010005776719410521657034422745420247776038773800884257053427613307533136967211117773163538694979873240586533059376229939176414961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (17679481702854816469010005776719410521657034422745420247776038773800884257053427613307533136967211117773163538694979873240586533059376229939176414961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (17679481702854816469010005776719410521657034422745420247776038773800884257053427613307533136967211117773163538694979873240586533059376229939176414961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2257597065983478002720006925742589046978607901034164667347902081509385634564515073235694471890317536275880725843344028164306640625 : Int) * 17679481702854816469010005776719410521657034422745420247776038773800884257053427613307533136967211117773163538694979873240586533059376229939176414961 = (2257597065983478002720006925742589046978607901034164667347902081509385634564515073235694471890317536275880725843344028164306640625 : Int) * 17679481702854816469010005776719410521657034422745420247776038773800884257053427613307533136967211117773163538694979873240586533059376229939176414961 := rfl
  have hBridge19 : (q11EdgeS001G000082F00LogP5 * (q11EdgeS001G000082F00LogY ^ 2)) = q11EdgeS001G000082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F00LogY ^ 2) 5 q11EdgeS001G000082F00LogP5 q11EdgeS001G000082F00LogP6 q11EdgeS001G000082F00LogP5_exact hBridge19
def q11EdgeS001G000082F00LogPositive : QI := ⟨((2344963368857 : Rat) / 1099511627776), ((2344963368859 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082F00LogPositive_exact : logPos q11EdgeS001G000082F00LogArgument q11EdgeS001G000082F00LogK = q11EdgeS001G000082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G000082F00LogArgument q11EdgeS001G000082F00LogK q11EdgeS001G000082F00LogDown q11EdgeS001G000082F00LogUp q11EdgeS001G000082F00LogY q11EdgeS001G000082F00LogH0 q11EdgeS001G000082F00LogP6 q11EdgeS001G000082F00LogPositive
    q11EdgeS001G000082F00LogDown_exact q11EdgeS001G000082F00LogUp_exact q11EdgeS001G000082F00LogY_exact q11EdgeS001G000082F00LogH0_exact q11EdgeS001G000082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F00LogDown = N3.frac (1159694170941) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082F00LogUp = N3.frac (579847085471) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G000082F00LogY = N3.frac (60182543165) (2259205798717) := rfl
  have hBridge7 : q11EdgeS001G000082F00LogH0 = N3.frac (343001402528865227391636593489746360996323900762818215636766893458286455793736343104658495180979196875248323372885719777367876) (342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451) := rfl
  have hBridge8 : q11EdgeS001G000082F00LogP6 = N3.frac (2257597065983478002720006925742589046978607901034164667347902081509385634564515073235694471890317536275880725843344028164306640625) (17679481702854816469010005776719410521657034422745420247776038773800884257053427613307533136967211117773163538694979873240586533059376229939176414961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1159694170941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1159694170940 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G000082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2259205798717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2259205798716 rfl
  have hInt15 : (0 : Int) * 2259205798717 ≤ (60182543165 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60182543165 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G000082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (774727423936589626028153372344096504338614137285872116062911029847304036109671997144374785553395246473140823007732488722248698991266456367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60182543165 : Int) * (343001402528865227391636593489746360996323900762818215636766893458286455793736343104658495180979196875248323372885719777367876 : Int) * (774727423936589626028153372344096504338614137285872116062911029847304036109671997144374785553395246473140823007732488722248698991266456367 : Int) = (20642696713348971705964709647690218355562935563979483689608001526596280752741401805525359998813225002911665341482573221113536387454367540 : Int) * 2259205798717 * 342920252938690362138984021273499299458470644193233725127135340740280800571356652978416296259819868811637131372920044855455451 := rfl
  have hBridge21 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogH0) = N3.frac (20642696713348971705964709647690218355562935563979483689608001526596280752741401805525359998813225002911665341482573221113536387454367540) (774727423936589626028153372344096504338614137285872116062911029847304036109671997144374785553395246473140823007732488722248698991266456367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (774727423936589626028153372344096504338614137285872116062911029847304036109671997144374785553395246473140823007732488722248698991266456367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (774727423936589626028153372344096504338614137285872116062911029847304036109671997144374785553395246473140823007732488722248698991266456367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (20642696713348971705964709647690218355562935563979483689608001526596280752741401805525359998813225002911665341482573221113536387454367540 : Int) * (774727423936589626028153372344096504338614137285872116062911029847304036109671997144374785553395246473140823007732488722248698991266456367 : Int) = (41285393426697943411929419295380436711125871127958967379216003053192561505482803611050719997626450005823330682965146442227072774908735080 : Int) * 1 * 774727423936589626028153372344096504338614137285872116062911029847304036109671997144374785553395246473140823007732488722248698991266456367 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogH0)) = N3.frac (41285393426697943411929419295380436711125871127958967379216003053192561505482803611050719997626450005823330682965146442227072774908735080) (774727423936589626028153372344096504338614137285872116062911029847304036109671997144374785553395246473140823007732488722248698991266456367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (17679481702854816469010005776719410521657034422745420247776038773800884257053427613307533136967211117773163538694979873240586533059376229939176414961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (39941587581400702899960195779058159811577594079380130182830689720899188011877260072064988418854952752368682286865254140362738713521962001145541300891134633405037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (60182543165 : Int) * (2257597065983478002720006925742589046978607901034164667347902081509385634564515073235694471890317536275880725843344028164306640625 : Int) * (39941587581400702899960195779058159811577594079380130182830689720899188011877260072064988418854952752368682286865254140362738713521962001145541300891134633405037 : Int) = (135867932872728018075524804217602314998646282835598663232382983092631949304809844372300318773290914272479645131458583002943360111710205078125 : Int) * 2259205798717 * 17679481702854816469010005776719410521657034422745420247776038773800884257053427613307533136967211117773163538694979873240586533059376229939176414961 := rfl
  have hBridge31 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogP6) = N3.frac (135867932872728018075524804217602314998646282835598663232382983092631949304809844372300318773290914272479645131458583002943360111710205078125) (39941587581400702899960195779058159811577594079380130182830689720899188011877260072064988418854952752368682286865254140362738713521962001145541300891134633405037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2259205798717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (60182543165 : Int) * (60182543165 : Int) * (5104010840956517918846089 : Int) = (3621938501807088217225 : Int) * 2259205798717 * 2259205798717 := rfl
  have hBridge36 : (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) = N3.frac (3621938501807088217225) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G000082F00LogY ^ 2) = (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogY) := pow_two q11EdgeS001G000082F00LogY
  have hBridge38 : (q11EdgeS001G000082F00LogY ^ 2) = N3.frac (3621938501807088217225) (5104010840956517918846089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5104010840956517918846089 - (3621938501807088217225 : Int) * 1) * (5104010840956517918846089 : Int) = (5100388902454710830628864 : Int) * 1 * 5104010840956517918846089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G000082F00LogY ^ 2)) = N3.frac (5100388902454710830628864) (5104010840956517918846089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (39941587581400702899960195779058159811577594079380130182830689720899188011877260072064988418854952752368682286865254140362738713521962001145541300891134633405037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5104010840956517918846089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (39913243994681897280520106290957719776102163689968427087655741903490359084721082651424432102813293968822409714503957881602139310139273314663446242446880236634112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5100388902454710830628864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (135867932872728018075524804217602314998646282835598663232382983092631949304809844372300318773290914272479645131458583002943360111710205078125 : Int) * 5104010840956517918846089 * (39913243994681897280520106290957719776102163689968427087655741903490359084721082651424432102813293968822409714503957881602139310139273314663446242446880236634112 : Int) = (135867932872728018075524804217602314998646282835598663232382983092631949304809844372300318773290914272479645131458583002943360111710205078125 : Int) * 39941587581400702899960195779058159811577594079380130182830689720899188011877260072064988418854952752368682286865254140362738713521962001145541300891134633405037 * (5100388902454710830628864 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogP6) / ((1 : Rat) - (q11EdgeS001G000082F00LogY ^ 2))) = N3.frac (135867932872728018075524804217602314998646282835598663232382983092631949304809844372300318773290914272479645131458583002943360111710205078125) (39913243994681897280520106290957719776102163689968427087655741903490359084721082651424432102813293968822409714503957881602139310139273314663446242446880236634112) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (39913243994681897280520106290957719776102163689968427087655741903490359084721082651424432102813293968822409714503957881602139310139273314663446242446880236634112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (19956621997340948640260053145478859888051081844984213543827870951745179542360541325712216051406646984411204857251978940801069655069636657331723121223440118317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (135867932872728018075524804217602314998646282835598663232382983092631949304809844372300318773290914272479645131458583002943360111710205078125 : Int) * (19956621997340948640260053145478859888051081844984213543827870951745179542360541325712216051406646984411204857251978940801069655069636657331723121223440118317056 : Int) = (135867932872728018075524804217602314998646282835598663232382983092631949304809844372300318773290914272479645131458583002943360111710205078125 : Int) * 1 * 39913243994681897280520106290957719776102163689968427087655741903490359084721082651424432102813293968822409714503957881602139310139273314663446242446880236634112 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogP6) / ((1 : Rat) - (q11EdgeS001G000082F00LogY ^ 2)))) = N3.frac (135867932872728018075524804217602314998646282835598663232382983092631949304809844372300318773290914272479645131458583002943360111710205078125) (19956621997340948640260053145478859888051081844984213543827870951745179542360541325712216051406646984411204857251978940801069655069636657331723121223440118317056) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS001G000082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G000082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G000082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G000082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((579847085471 : Int) * 1099511627776 - (1159694170941 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G000082F00LogUp - q11EdgeS001G000082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159694170941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1159694170941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1159694170941 : Int) = (1 : Int) * 1099511627776 * (1159694170941 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G000082F00LogUp - q11EdgeS001G000082F00LogDown) / q11EdgeS001G000082F00LogDown) = N3.frac (1) (1159694170941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (774727423936589626028153372344096504338614137285872116062911029847304036109671997144374785553395246473140823007732488722248698991266456367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (19956621997340948640260053145478859888051081844984213543827870951745179542360541325712216051406646984411204857251978940801069655069636657331723121223440118317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((41285393426697943411929419295380436711125871127958967379216003053192561505482803611050719997626450005823330682965146442227072774908735080 : Int) * 19956621997340948640260053145478859888051081844984213543827870951745179542360541325712216051406646984411204857251978940801069655069636657331723121223440118317056 - (135867932872728018075524804217602314998646282835598663232382983092631949304809844372300318773290914272479645131458583002943360111710205078125 : Int) * 774727423936589626028153372344096504338614137285872116062911029847304036109671997144374785553395246473140823007732488722248698991266456367) * (658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848 : Int) = (35095260411167809432570039588780220887567649611581253134929013585968657101844681562222418841990478439653634860608117287577734672581811698750189475646417095313395 : Int) * 774727423936589626028153372344096504338614137285872116062911029847304036109671997144374785553395246473140823007732488722248698991266456367 * 19956621997340948640260053145478859888051081844984213543827870951745179542360541325712216051406646984411204857251978940801069655069636657331723121223440118317056 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogP6) / ((1 : Rat) - (q11EdgeS001G000082F00LogY ^ 2))))) = N3.frac (35095260411167809432570039588780220887567649611581253134929013585968657101844681562222418841990478439653634860608117287577734672581811698750189475646417095313395) (658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G000082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (314029944378019001545229794407273471978037691538085483048591490463061773728321964143992962692460704081330185074479725383012437161110882612203055858790170624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((35095260411167809432570039588780220887567649611581253134929013585968657101844681562222418841990478439653634860608117287577734672581811698750189475646417095313395 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848) * (314029944378019001545229794407273471978037691538085483048591490463061773728321964143992962692460704081330185074479725383012437161110882612203055858790170624000000000000000000000 : Int) = (669741635911920852317265223241843669326512642557549415630842602508832038611040373221237099123615809623970894063920195872843006758497104703382625001754050915735444071618655257999 : Int) * 658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogP6) / ((1 : Rat) - (q11EdgeS001G000082F00LogY ^ 2))))) + ((q11EdgeS001G000082F00LogK : Rat) * L2.lo)) = N3.frac (669741635911920852317265223241843669326512642557549415630842602508832038611040373221237099123615809623970894063920195872843006758497104703382625001754050915735444071618655257999) (314029944378019001545229794407273471978037691538085483048591490463061773728321964143992962692460704081330185074479725383012437161110882612203055858790170624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (774727423936589626028153372344096504338614137285872116062911029847304036109671997144374785553395246473140823007732488722248698991266456367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (19956621997340948640260053145478859888051081844984213543827870951745179542360541325712216051406646984411204857251978940801069655069636657331723121223440118317056 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((41285393426697943411929419295380436711125871127958967379216003053192561505482803611050719997626450005823330682965146442227072774908735080 : Int) * 19956621997340948640260053145478859888051081844984213543827870951745179542360541325712216051406646984411204857251978940801069655069636657331723121223440118317056 + (135867932872728018075524804217602314998646282835598663232382983092631949304809844372300318773290914272479645131458583002943360111710205078125 : Int) * 774727423936589626028153372344096504338614137285872116062911029847304036109671997144374785553395246473140823007732488722248698991266456367) * (658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848 : Int) = (35095260411167809441537323158380270080552286689943005924839668253118168875181958446336127496107928168225455899645317629561391251258078176944451243019290630469645 : Int) * 774727423936589626028153372344096504338614137285872116062911029847304036109671997144374785553395246473140823007732488722248698991266456367 * 19956621997340948640260053145478859888051081844984213543827870951745179542360541325712216051406646984411204857251978940801069655069636657331723121223440118317056 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogP6) / ((1 : Rat) - (q11EdgeS001G000082F00LogY ^ 2))))) = N3.frac (35095260411167809441537323158380270080552286689943005924839668253118168875181958446336127496107928168225455899645317629561391251258078176944451243019290630469645) (658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159694170941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((35095260411167809441537323158380270080552286689943005924839668253118168875181958446336127496107928168225455899645317629561391251258078176944451243019290630469645 : Int) * 1159694170941 + (1 : Int) * 658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848) * (658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848 : Int) = (35095260411735690648854141082060490088571914268789259975759105043104902810414274300648207589466365730989205590587440155807063425197917663194441663451175596636173 : Int) * 658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848 * 1159694170941 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogP6) / ((1 : Rat) - (q11EdgeS001G000082F00LogY ^ 2))))) + ((q11EdgeS001G000082F00LogUp - q11EdgeS001G000082F00LogDown) / q11EdgeS001G000082F00LogDown)) = N3.frac (35095260411735690648854141082060490088571914268789259975759105043104902810414274300648207589466365730989205590587440155807063425197917663194441663451175596636173) (658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G000082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (314029944378019001545229794407273471978037691538085483048591490463061773728321964143992962692460704081330185074479725383012437161110882612203055858790170624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((35095260411735690648854141082060490088571914268789259975759105043104902810414274300648207589466365730989205590587440155807063425197917663194441663451175596636173 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848) * (314029944378019001545229794407273471978037691538085483048591490463061773728321964143992962692460704081330185074479725383012437161110882612203055858790170624000000000000000000000 : Int) = (669741635912191639183577158223674754110252690927248137502098071144290833609880968448787873470048295625262684129241441504864928885974775315519255099933225591866987511961139051121 : Int) * 658568525912251305128581753800802376305685700884479046946319741407590924897897863748503129696419350485569760289315305046435298617298009691946863000373523904462848 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogP6) / ((1 : Rat) - (q11EdgeS001G000082F00LogY ^ 2))))) + ((q11EdgeS001G000082F00LogUp - q11EdgeS001G000082F00LogDown) / q11EdgeS001G000082F00LogDown)) + ((q11EdgeS001G000082F00LogK : Rat) * L2.hi)) = N3.frac (669741635912191639183577158223674754110252690927248137502098071144290833609880968448787873470048295625262684129241441504864928885974775315519255099933225591866987511961139051121) (314029944378019001545229794407273471978037691538085483048591490463061773728321964143992962692460704081330185074479725383012437161110882612203055858790170624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (314029944378019001545229794407273471978037691538085483048591490463061773728321964143992962692460704081330185074479725383012437161110882612203055858790170624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2344963368857 : Int) * 314029944378019001545229794407273471978037691538085483048591490463061773728321964143992962692460704081330185074479725383012437161110882612203055858790170624000000000000000000000 ≤ (669741635911920852317265223241843669326512642557549415630842602508832038611040373221237099123615809623970894063920195872843006758497104703382625001754050915735444071618655257999 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 221469130772039843866062222808344586622073488154059689889932348941752772692065394834112004854164091051674065217312189484728352962993503855641594829383666595636765850661734580224 rfl
  have hInt114 : (669741635911920852317265223241843669326512642557549415630842602508832038611040373221237099123615809623970894063920195872843006758497104703382625001754050915735444071618655257999 : Int) * 1099511627776 < ((2344963368857 : Int)+1) * 314029944378019001545229794407273471978037691538085483048591490463061773728321964143992962692460704081330185074479725383012437161110882612203055858790170624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 92560813605979157679167571598928885355964203384025793158659141521309001036256569309880957838296613029656119857167535898284084198117378756561461029406504028363234149338265419775 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogP6) / ((1 : Rat) - (q11EdgeS001G000082F00LogY ^ 2))))) + ((q11EdgeS001G000082F00LogK : Rat) * L2.lo))) = N3.frac (2344963368857) 1099511627776 := root129_rdn_cert (2344963368857 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (314029944378019001545229794407273471978037691538085483048591490463061773728321964143992962692460704081330185074479725383012437161110882612203055858790170624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2344963368859 : Int)-1) * 314029944378019001545229794407273471978037691538085483048591490463061773728321964143992962692460704081330185074479725383012437161110882612203055858790170624000000000000000000000 < (669741635912191639183577158223674754110252690927248137502098071144290833609880968448787873470048295625262684129241441504864928885974775315519255099933225591866987511961139051121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205172494553018571970205444046956634852452515986767230956354100229401890356832454025364263928372720436572033363185972601002507644987121807617580828224438761856268153130787536895 rfl
  have hInt118 : (669741635912191639183577158223674754110252690927248137502098071144290833609880968448787873470048295625262684129241441504864928885974775315519255099933225591866987511961139051121 : Int) * 1099511627776 ≤ (2344963368859 : Int) * 314029944378019001545229794407273471978037691538085483048591490463061773728321964143992962692460704081330185074479725383012437161110882612203055858790170624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 108857449825000429575024350360316837125585175551318252092237390233659883371489510118628698764087983644758151711293752782009929516123760804585475030565731862143731846869212463104 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogP6) / ((1 : Rat) - (q11EdgeS001G000082F00LogY ^ 2))))) + ((q11EdgeS001G000082F00LogUp - q11EdgeS001G000082F00LogDown) / q11EdgeS001G000082F00LogDown)) + ((q11EdgeS001G000082F00LogK : Rat) * L2.hi))) = N3.frac (2344963368859) 1099511627776 := root129_rup_cert (2344963368859 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G000082F00LogPositive.lo = N3.frac (2344963368857) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G000082F00LogPositive.hi = N3.frac (2344963368859) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2344963368857 : Int) * 1099511627776 = (2344963368857 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogH0)) - ((2 : Rat) * ((q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogP6) / ((1 : Rat) - (q11EdgeS001G000082F00LogY ^ 2))))) + ((q11EdgeS001G000082F00LogK : Rat) * L2.lo))) = q11EdgeS001G000082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2344963368859 : Int) * 1099511627776 = (2344963368859 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogH0)) + ((2 : Rat) * ((q11EdgeS001G000082F00LogY * q11EdgeS001G000082F00LogP6) / ((1 : Rat) - (q11EdgeS001G000082F00LogY ^ 2))))) + ((q11EdgeS001G000082F00LogUp - q11EdgeS001G000082F00LogDown) / q11EdgeS001G000082F00LogDown)) + ((q11EdgeS001G000082F00LogK : Rat) * L2.hi))) = q11EdgeS001G000082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G000082F00LogValue : QI := ⟨((2344963368857 : Rat) / 1099511627776), ((2344963368859 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G000082F00LogValue_exact : logI q11EdgeS001G000082F00LogArgument = q11EdgeS001G000082F00LogValue := by
  refine q11LogI082_exact q11EdgeS001G000082F00LogArgument q11EdgeS001G000082F00LogK q11EdgeS001G000082F00LogPositive q11EdgeS001G000082F00LogValue q11EdgeS001G000082F00LogK_exact q11EdgeS001G000082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F00LogArgument = N3.frac (13209668275850344892462342622795023818811481) (1565518762650691635176125496485812025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1565518762650691635176125496485812025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1565518762650691635176125496485812024999999 rfl
  have hInt7 : (0 : Int) * 1565518762650691635176125496485812025000000 < (13209668275850344892462342622795023818811481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13209668275850344892462342622795023818811480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G000082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082F00LogPositive.lo = N3.frac (2344963368857) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G000082F00LogPositive.hi = N3.frac (2344963368859) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G000082F00LogValue.lo = N3.frac (2344963368857) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G000082F00LogValue.hi = N3.frac (2344963368859) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2344963368857 : Int) * 1099511627776 = (2344963368857 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G000082F00LogPositive.lo = q11EdgeS001G000082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2344963368859 : Int) * 1099511627776 = (2344963368859 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G000082F00LogPositive.hi = q11EdgeS001G000082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G000082F00AtanMagnitude : Rat := ((1211140727151328014647 : Rat) / 29648921975000000000)
def q11EdgeS001G000082F00AtanReduced : Rat := ((29648921975000000000 : Rat) / 1211140727151328014647)
def q11EdgeS001G000082F00AtanRatio : Rat := ((29648921975000000000 : Rat) / 1211140727151328014647)
def q11EdgeS001G000082F00AtanDown : Rat := ((26916223467 : Rat) / 1099511627776)
def q11EdgeS001G000082F00AtanUp : Rat := ((6729055867 : Rat) / 274877906944)
def q11EdgeS001G000082F00AtanIndex : Nat := 0
theorem q11EdgeS001G000082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G000082F00AtanArgument = q11EdgeS001G000082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G000082F00AtanArgument = N3.frac (1211140727151328014647) (29648921975000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29648921975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29648921974999999999 rfl
  have hInt5 : (0 : Int) * 29648921975000000000 ≤ (1211140727151328014647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1211140727151328014647 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G000082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G000082F00AtanMagnitude = N3.frac (1211140727151328014647) (29648921975000000000) := rfl
  have hInt8 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1211140727151328014647 : Int) * 29648921975000000000 = (1211140727151328014647 : Int) * 29648921975000000000 := rfl
  have hBridge11 : q11EdgeS001G000082F00AtanArgument = q11EdgeS001G000082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G000082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G000082F00AtanMagnitude = q11EdgeS001G000082F00AtanReduced := by
  have hBridge1 : q11EdgeS001G000082F00AtanMagnitude = N3.frac (1211140727151328014647) (29648921975000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (29648921975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29648921974999999999 rfl
  have hInt5 : (1 : Int) * 29648921975000000000 < (1211140727151328014647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1181491805176328014646 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G000082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (29648921975000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1211140727151328014647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1211140727151328014647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 29648921975000000000 * (1211140727151328014647 : Int) = (29648921975000000000 : Int) * 1 * (1211140727151328014647 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G000082F00AtanMagnitude) = N3.frac (29648921975000000000) (1211140727151328014647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G000082F00AtanReduced = N3.frac (29648921975000000000) (1211140727151328014647) := rfl
  have hInt14 : (1211140727151328014647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1211140727151328014647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (29648921975000000000 : Int) * 1211140727151328014647 = (29648921975000000000 : Int) * 1211140727151328014647 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G000082F00AtanMagnitude) = q11EdgeS001G000082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G000082F00AtanIndex_exact : atIdx q11EdgeS001G000082F00AtanReduced = q11EdgeS001G000082F00AtanIndex := by
  have hBridge1 : q11EdgeS001G000082F00AtanReduced = N3.frac (29648921975000000000) (1211140727151328014647) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1211140727151328014647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1211140727151328014646 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (29648921975000000000 : Int) * 8 < (1 : Int) * 1211140727151328014647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 973949351351328014646 rfl
  have hBridge13 : q11EdgeS001G000082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G000082F00AtanIndex]
theorem q11EdgeS001G000082F00AtanRatio_exact : (q11EdgeS001G000082F00AtanReduced - (q11EdgeS001G000082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G000082F00AtanReduced * ((q11EdgeS001G000082F00AtanIndex : Rat) / 4)) = q11EdgeS001G000082F00AtanRatio := by
  have hBridge1 : q11EdgeS001G000082F00AtanReduced = N3.frac (29648921975000000000) (1211140727151328014647) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G000082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G000082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G000082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G000082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1211140727151328014647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1211140727151328014647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((29648921975000000000 : Int) * 1 - (0 : Int) * 1211140727151328014647) * (1211140727151328014647 : Int) = (29648921975000000000 : Int) * 1211140727151328014647 * 1 := rfl
  have hBridge16 : (q11EdgeS001G000082F00AtanReduced - ((q11EdgeS001G000082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (29648921975000000000) (1211140727151328014647) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1211140727151328014647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29648921975000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1211140727151328014647 * 1 := rfl
  have hBridge22 : (q11EdgeS001G000082F00AtanReduced * ((q11EdgeS001G000082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G000082F00AtanReduced * ((q11EdgeS001G000082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1211140727151328014647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1211140727151328014647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (29648921975000000000 : Int) * 1 * (1211140727151328014647 : Int) = (29648921975000000000 : Int) * 1211140727151328014647 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082F00AtanReduced - ((q11EdgeS001G000082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082F00AtanReduced * ((q11EdgeS001G000082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (29648921975000000000) (1211140727151328014647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G000082F00AtanRatio = N3.frac (29648921975000000000) (1211140727151328014647) := rfl
  have hInt35 : (1211140727151328014647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1211140727151328014647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (29648921975000000000 : Int) * 1211140727151328014647 = (29648921975000000000 : Int) * 1211140727151328014647 := rfl
  have hBridge38 : ((q11EdgeS001G000082F00AtanReduced - ((q11EdgeS001G000082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G000082F00AtanReduced * ((q11EdgeS001G000082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G000082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G000082F00AtanDown_exact : rdn q11EdgeS001G000082F00AtanRatio = q11EdgeS001G000082F00AtanDown := by
  have hBridge1 : q11EdgeS001G000082F00AtanRatio = N3.frac (29648921975000000000) (1211140727151328014647) := rfl
  have hInt2 : 0 < (1211140727151328014647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26916223467 : Int) * 1211140727151328014647 ≤ (29648921975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 545847609543898878851 rfl
  have hInt4 : (29648921975000000000 : Int) * 1099511627776 < ((26916223467 : Int)+1) * 1211140727151328014647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 665293117607429135795 rfl
  have hBridge5 : (rdn q11EdgeS001G000082F00AtanRatio) = N3.frac (26916223467) 1099511627776 := root129_rdn_cert (26916223467 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26916223467 : Int) * 1099511627776 = (26916223467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G000082F00AtanRatio) = q11EdgeS001G000082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G000082F00AtanUp_exact : rup q11EdgeS001G000082F00AtanRatio = q11EdgeS001G000082F00AtanUp := by
  have hBridge1 : q11EdgeS001G000082F00AtanRatio = N3.frac (29648921975000000000) (1211140727151328014647) := rfl
  have hInt2 : 0 < (1211140727151328014647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26916223468 : Int)-1) * 1211140727151328014647 < (29648921975000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 545847609543898878850 rfl
  have hInt4 : (29648921975000000000 : Int) * 1099511627776 ≤ (26916223468 : Int) * 1211140727151328014647 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 665293117607429135796 rfl
  have hBridge5 : (rup q11EdgeS001G000082F00AtanRatio) = N3.frac (26916223468) 1099511627776 := root129_rup_cert (26916223468 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G000082F00AtanUp = N3.frac (6729055867) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26916223468 : Int) * 274877906944 = (6729055867 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G000082F00AtanRatio) = q11EdgeS001G000082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G000082F00AtanH0 : Rat := ((141995382906096499768289942132500522712685559946651007962720677708101975330499768667104091863460431511379677234454140795011 : Rat) / (55 * 2 ^ 400))
def q11EdgeS001G000082F00AtanH1 : Rat := ((117437063372182901213682269625953813186841820538344322140030276249150277608455828707490636361567663 : Rat) / (165 * 2 ^ 320))
def q11EdgeS001G000082F00AtanH2 : Rat := ((19427002184539857583519908643942910239933975526817380709665346594986331251 : Rat) / (55 * 2 ^ 240))
def q11EdgeS001G000082F00AtanH3 : Rat := ((16069028333022124146481454760612186362830479314391 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G000082F00AtanH4 : Rat := ((13291663667989391588267135 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G000082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G000082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G000082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G000082F00AtanP1 : Rat := ((724483085725481500089 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G000082F00AtanP2 : Rat := ((524875741502315376116136396101385707007921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G000082F00AtanP3 : Rat := ((380263596826047618636979768059818765110568319567975366885204969 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G000082F00AtanP4 : Rat := ((275494544017605391761622323004264239148575509061759301432494838370928001370356742241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G000082F00AtanP5 : Rat := ((199591137350409243596321125615872109326940271521755634690870730698241374656770723610490550503075791559449 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G000082F00AtanP6 : Rat := ((144600403071082892542623758619170418104202863385304403161083292966887300686521764859210024457293346173937411289175145142290961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G000082F00AtanH6_exact : hsum (-q11EdgeS001G000082F00AtanDown ^ 2) 6 0 = q11EdgeS001G000082F00AtanH6 := by
  have hBridge1 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26916223467 : Int) * (26916223467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (724483085725481500089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00AtanDown ^ 2) = (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) := pow_two q11EdgeS001G000082F00AtanDown
  have hBridge8 : (q11EdgeS001G000082F00AtanDown ^ 2) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F00AtanDown ^ 2)) = N3.frac (-724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G000082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G000082F00AtanH5_exact : hsum (-q11EdgeS001G000082F00AtanDown ^ 2) 5 1 = q11EdgeS001G000082F00AtanH5 := by
  have hBridge1 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26916223467 : Int) * (26916223467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (724483085725481500089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00AtanDown ^ 2) = (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) := pow_two q11EdgeS001G000082F00AtanDown
  have hBridge8 : (q11EdgeS001G000082F00AtanDown ^ 2) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F00AtanDown ^ 2)) = N3.frac (-724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-724483085725481500089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH6)) = q11EdgeS001G000082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F00AtanDown ^ 2) 5 0 q11EdgeS001G000082F00AtanH6 q11EdgeS001G000082F00AtanH5 q11EdgeS001G000082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_154504e88ea67050 : q11EdgeS001G000082F00AtanH4 = N3.frac (13291663667989391588267135) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F00AtanH4_exact : hsum (-q11EdgeS001G000082F00AtanDown ^ 2) 4 2 = q11EdgeS001G000082F00AtanH4 := by
  have hBridge1 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26916223467 : Int) * (26916223467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (724483085725481500089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00AtanDown ^ 2) = (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) := pow_two q11EdgeS001G000082F00AtanDown
  have hBridge8 : (q11EdgeS001G000082F00AtanDown ^ 2) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F00AtanDown ^ 2)) = N3.frac (-724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F00AtanH4 = N3.frac (13291663667989391588267135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_154504e88ea67050
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-724483085725481500089 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-724483085725481500089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH5) = N3.frac (-724483085725481500089) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-724483085725481500089 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291663667989391588267135 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH5)) = N3.frac (13291663667989391588267135) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291663667989391588267135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291663667989391588267135 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH5)) = q11EdgeS001G000082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F00AtanDown ^ 2) 4 1 q11EdgeS001G000082F00AtanH5 q11EdgeS001G000082F00AtanH4 q11EdgeS001G000082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2e3b898082a8406b : q11EdgeS001G000082F00AtanH3 = N3.frac (16069028333022124146481454760612186362830479314391) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F00AtanH3_exact : hsum (-q11EdgeS001G000082F00AtanDown ^ 2) 3 3 = q11EdgeS001G000082F00AtanH3 := by
  have hBridge1 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26916223467 : Int) * (26916223467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (724483085725481500089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00AtanDown ^ 2) = (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) := pow_two q11EdgeS001G000082F00AtanDown
  have hBridge8 : (q11EdgeS001G000082F00AtanDown ^ 2) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F00AtanDown ^ 2)) = N3.frac (-724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F00AtanH3 = N3.frac (16069028333022124146481454760612186362830479314391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e3b898082a8406b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F00AtanH4 = N3.frac (13291663667989391588267135) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_154504e88ea67050
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-724483085725481500089 : Int) * (13291663667989391588267135 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1069953945401136251296914180989550483539808335 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH4) = N3.frac (-1069953945401136251296914180989550483539808335) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1069953945401136251296914180989550483539808335 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16069028333022124146481454760612186362830479314391 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH4)) = N3.frac (16069028333022124146481454760612186362830479314391) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16069028333022124146481454760612186362830479314391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16069028333022124146481454760612186362830479314391 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH4)) = q11EdgeS001G000082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F00AtanDown ^ 2) 3 2 q11EdgeS001G000082F00AtanH4 q11EdgeS001G000082F00AtanH3 q11EdgeS001G000082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_657f68a16197fdaa : q11EdgeS001G000082F00AtanH2 = N3.frac (19427002184539857583519908643942910239933975526817380709665346594986331251) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F00AtanH2_exact : hsum (-q11EdgeS001G000082F00AtanDown ^ 2) 2 4 = q11EdgeS001G000082F00AtanH2 := by
  have hBridge1 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26916223467 : Int) * (26916223467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (724483085725481500089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00AtanDown ^ 2) = (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) := pow_two q11EdgeS001G000082F00AtanDown
  have hBridge8 : (q11EdgeS001G000082F00AtanDown ^ 2) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F00AtanDown ^ 2)) = N3.frac (-724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F00AtanH2 = N3.frac (19427002184539857583519908643942910239933975526817380709665346594986331251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_657f68a16197fdaa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F00AtanH3 = N3.frac (16069028333022124146481454760612186362830479314391) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2e3b898082a8406b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-724483085725481500089 : Int) * (16069028333022124146481454760612186362830479314391 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-1663105604474008379272772845838686833669467762885565934464323846497257 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH3) = N3.frac (-1663105604474008379272772845838686833669467762885565934464323846497257) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-1663105604474008379272772845838686833669467762885565934464323846497257 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19427002184539857583519908643942910239933975526817380709665346594986331251 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH3)) = N3.frac (19427002184539857583519908643942910239933975526817380709665346594986331251) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19427002184539857583519908643942910239933975526817380709665346594986331251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19427002184539857583519908643942910239933975526817380709665346594986331251 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH3)) = q11EdgeS001G000082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F00AtanDown ^ 2) 2 3 q11EdgeS001G000082F00AtanH3 q11EdgeS001G000082F00AtanH2 q11EdgeS001G000082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0d08c6b450180b84 : q11EdgeS001G000082F00AtanH1 = N3.frac (117437063372182901213682269625953813186841820538344322140030276249150277608455828707490636361567663) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F00AtanH1_exact : hsum (-q11EdgeS001G000082F00AtanDown ^ 2) 1 5 = q11EdgeS001G000082F00AtanH1 := by
  have hBridge1 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26916223467 : Int) * (26916223467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (724483085725481500089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00AtanDown ^ 2) = (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) := pow_two q11EdgeS001G000082F00AtanDown
  have hBridge8 : (q11EdgeS001G000082F00AtanDown ^ 2) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F00AtanDown ^ 2)) = N3.frac (-724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F00AtanH1 = N3.frac (117437063372182901213682269625953813186841820538344322140030276249150277608455828707490636361567663) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0d08c6b450180b84
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F00AtanH2 = N3.frac (19427002184539857583519908643942910239933975526817380709665346594986331251) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_657f68a16197fdaa
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-724483085725481500089 : Int) * (19427002184539857583519908643942910239933975526817380709665346594986331251 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-14074534489051106014641404457184372102309397090526735685670727023935769826467181257426139981339 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH2) = N3.frac (-14074534489051106014641404457184372102309397090526735685670727023935769826467181257426139981339) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-14074534489051106014641404457184372102309397090526735685670727023935769826467181257426139981339 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (117437063372182901213682269625953813186841820538344322140030276249150277608455828707490636361567663 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH2)) = N3.frac (117437063372182901213682269625953813186841820538344322140030276249150277608455828707490636361567663) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (117437063372182901213682269625953813186841820538344322140030276249150277608455828707490636361567663 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (117437063372182901213682269625953813186841820538344322140030276249150277608455828707490636361567663 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH2)) = q11EdgeS001G000082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F00AtanDown ^ 2) 1 4 q11EdgeS001G000082F00AtanH2 q11EdgeS001G000082F00AtanH1 q11EdgeS001G000082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b4a87c936d5eb9cf : q11EdgeS001G000082F00AtanH0 = N3.frac (141995382906096499768289942132500522712685559946651007962720677708101975330499768667104091863460431511379677234454140795011) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F00AtanH0_exact : hsum (-q11EdgeS001G000082F00AtanDown ^ 2) 0 6 = q11EdgeS001G000082F00AtanH0 := by
  have hBridge1 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26916223467 : Int) * (26916223467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (724483085725481500089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G000082F00AtanDown ^ 2) = (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) := pow_two q11EdgeS001G000082F00AtanDown
  have hBridge8 : (q11EdgeS001G000082F00AtanDown ^ 2) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G000082F00AtanDown ^ 2)) = N3.frac (-724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G000082F00AtanH0 = N3.frac (141995382906096499768289942132500522712685559946651007962720677708101975330499768667104091863460431511379677234454140795011) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b4a87c936d5eb9cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G000082F00AtanH1 = N3.frac (117437063372182901213682269625953813186841820538344322140030276249150277608455828707490636361567663) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0d08c6b450180b84
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-724483085725481500089 : Int) * (117437063372182901213682269625953813186841820538344322140030276249150277608455828707490636361567663 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-28360388683472662785612327665130375448258658956285242965586901633643880426497037526402566947149217594997224046971340669 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH1) = N3.frac (-28360388683472662785612327665130375448258658956285242965586901633643880426497037526402566947149217594997224046971340669) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-28360388683472662785612327665130375448258658956285242965586901633643880426497037526402566947149217594997224046971340669 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141995382906096499768289942132500522712685559946651007962720677708101975330499768667104091863460431511379677234454140795011 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH1)) = N3.frac (141995382906096499768289942132500522712685559946651007962720677708101975330499768667104091863460431511379677234454140795011) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141995382906096499768289942132500522712685559946651007962720677708101975330499768667104091863460431511379677234454140795011 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141995382906096499768289942132500522712685559946651007962720677708101975330499768667104091863460431511379677234454140795011 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G000082F00AtanDown ^ 2)) * q11EdgeS001G000082F00AtanH1)) = q11EdgeS001G000082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G000082F00AtanDown ^ 2) 0 5 q11EdgeS001G000082F00AtanH1 q11EdgeS001G000082F00AtanH0 q11EdgeS001G000082F00AtanH1_exact hBridge33
theorem q11EdgeS001G000082F00AtanP0_exact : (q11EdgeS001G000082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G000082F00AtanP0 := by
  have hBridge1 : q11EdgeS001G000082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G000082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a57e8368105d251f : q11EdgeS001G000082F00AtanP1 = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F00AtanP1_exact : (q11EdgeS001G000082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G000082F00AtanP1 := by
  have hBridge1 : q11EdgeS001G000082F00AtanP1 = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a57e8368105d251f
  have hBridge2 : q11EdgeS001G000082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26916223467 : Int) * (26916223467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (724483085725481500089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F00AtanDown ^ 2) = (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) := pow_two q11EdgeS001G000082F00AtanDown
  have hBridge10 : (q11EdgeS001G000082F00AtanDown ^ 2) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (724483085725481500089 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (724483085725481500089 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F00AtanP0 * (q11EdgeS001G000082F00AtanDown ^ 2)) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (724483085725481500089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (724483085725481500089 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F00AtanP0 * (q11EdgeS001G000082F00AtanDown ^ 2)) = q11EdgeS001G000082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F00AtanDown ^ 2) 0 q11EdgeS001G000082F00AtanP0 q11EdgeS001G000082F00AtanP1 q11EdgeS001G000082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1151ebef1d23013a : q11EdgeS001G000082F00AtanP2 = N3.frac (524875741502315376116136396101385707007921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F00AtanP2_exact : (q11EdgeS001G000082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G000082F00AtanP2 := by
  have hBridge1 : q11EdgeS001G000082F00AtanP2 = N3.frac (524875741502315376116136396101385707007921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1151ebef1d23013a
  have hBridge2 : q11EdgeS001G000082F00AtanP1 = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a57e8368105d251f
  have hBridge3 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26916223467 : Int) * (26916223467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (724483085725481500089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F00AtanDown ^ 2) = (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) := pow_two q11EdgeS001G000082F00AtanDown
  have hBridge10 : (q11EdgeS001G000082F00AtanDown ^ 2) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (724483085725481500089 : Int) * (724483085725481500089 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (524875741502315376116136396101385707007921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F00AtanP1 * (q11EdgeS001G000082F00AtanDown ^ 2)) = N3.frac (524875741502315376116136396101385707007921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (524875741502315376116136396101385707007921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (524875741502315376116136396101385707007921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F00AtanP1 * (q11EdgeS001G000082F00AtanDown ^ 2)) = q11EdgeS001G000082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F00AtanDown ^ 2) 1 q11EdgeS001G000082F00AtanP1 q11EdgeS001G000082F00AtanP2 q11EdgeS001G000082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d9d96b3a59b590c9 : q11EdgeS001G000082F00AtanP3 = N3.frac (380263596826047618636979768059818765110568319567975366885204969) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F00AtanP3_exact : (q11EdgeS001G000082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G000082F00AtanP3 := by
  have hBridge1 : q11EdgeS001G000082F00AtanP3 = N3.frac (380263596826047618636979768059818765110568319567975366885204969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d9d96b3a59b590c9
  have hBridge2 : q11EdgeS001G000082F00AtanP2 = N3.frac (524875741502315376116136396101385707007921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1151ebef1d23013a
  have hBridge3 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26916223467 : Int) * (26916223467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (724483085725481500089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F00AtanDown ^ 2) = (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) := pow_two q11EdgeS001G000082F00AtanDown
  have hBridge10 : (q11EdgeS001G000082F00AtanDown ^ 2) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (524875741502315376116136396101385707007921 : Int) * (724483085725481500089 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (380263596826047618636979768059818765110568319567975366885204969 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F00AtanP2 * (q11EdgeS001G000082F00AtanDown ^ 2)) = N3.frac (380263596826047618636979768059818765110568319567975366885204969) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (380263596826047618636979768059818765110568319567975366885204969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (380263596826047618636979768059818765110568319567975366885204969 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F00AtanP2 * (q11EdgeS001G000082F00AtanDown ^ 2)) = q11EdgeS001G000082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F00AtanDown ^ 2) 2 q11EdgeS001G000082F00AtanP2 q11EdgeS001G000082F00AtanP3 q11EdgeS001G000082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_aafca810d9b039f8 : q11EdgeS001G000082F00AtanP4 = N3.frac (275494544017605391761622323004264239148575509061759301432494838370928001370356742241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F00AtanP4_exact : (q11EdgeS001G000082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G000082F00AtanP4 := by
  have hBridge1 : q11EdgeS001G000082F00AtanP4 = N3.frac (275494544017605391761622323004264239148575509061759301432494838370928001370356742241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aafca810d9b039f8
  have hBridge2 : q11EdgeS001G000082F00AtanP3 = N3.frac (380263596826047618636979768059818765110568319567975366885204969) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_d9d96b3a59b590c9
  have hBridge3 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26916223467 : Int) * (26916223467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (724483085725481500089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F00AtanDown ^ 2) = (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) := pow_two q11EdgeS001G000082F00AtanDown
  have hBridge10 : (q11EdgeS001G000082F00AtanDown ^ 2) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (380263596826047618636979768059818765110568319567975366885204969 : Int) * (724483085725481500089 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (275494544017605391761622323004264239148575509061759301432494838370928001370356742241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F00AtanP3 * (q11EdgeS001G000082F00AtanDown ^ 2)) = N3.frac (275494544017605391761622323004264239148575509061759301432494838370928001370356742241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (275494544017605391761622323004264239148575509061759301432494838370928001370356742241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (275494544017605391761622323004264239148575509061759301432494838370928001370356742241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F00AtanP3 * (q11EdgeS001G000082F00AtanDown ^ 2)) = q11EdgeS001G000082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F00AtanDown ^ 2) 3 q11EdgeS001G000082F00AtanP3 q11EdgeS001G000082F00AtanP4 q11EdgeS001G000082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_93a4d7ad5bd841cb : q11EdgeS001G000082F00AtanP5 = N3.frac (199591137350409243596321125615872109326940271521755634690870730698241374656770723610490550503075791559449) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F00AtanP5_exact : (q11EdgeS001G000082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G000082F00AtanP5 := by
  have hBridge1 : q11EdgeS001G000082F00AtanP5 = N3.frac (199591137350409243596321125615872109326940271521755634690870730698241374656770723610490550503075791559449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93a4d7ad5bd841cb
  have hBridge2 : q11EdgeS001G000082F00AtanP4 = N3.frac (275494544017605391761622323004264239148575509061759301432494838370928001370356742241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_aafca810d9b039f8
  have hBridge3 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26916223467 : Int) * (26916223467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (724483085725481500089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F00AtanDown ^ 2) = (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) := pow_two q11EdgeS001G000082F00AtanDown
  have hBridge10 : (q11EdgeS001G000082F00AtanDown ^ 2) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (275494544017605391761622323004264239148575509061759301432494838370928001370356742241 : Int) * (724483085725481500089 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (199591137350409243596321125615872109326940271521755634690870730698241374656770723610490550503075791559449 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F00AtanP4 * (q11EdgeS001G000082F00AtanDown ^ 2)) = N3.frac (199591137350409243596321125615872109326940271521755634690870730698241374656770723610490550503075791559449) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (199591137350409243596321125615872109326940271521755634690870730698241374656770723610490550503075791559449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (199591137350409243596321125615872109326940271521755634690870730698241374656770723610490550503075791559449 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F00AtanP4 * (q11EdgeS001G000082F00AtanDown ^ 2)) = q11EdgeS001G000082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F00AtanDown ^ 2) 4 q11EdgeS001G000082F00AtanP4 q11EdgeS001G000082F00AtanP5 q11EdgeS001G000082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d0de82c647c66f8e : q11EdgeS001G000082F00AtanP6 = N3.frac (144600403071082892542623758619170418104202863385304403161083292966887300686521764859210024457293346173937411289175145142290961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F00AtanP6_exact : (q11EdgeS001G000082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G000082F00AtanP6 := by
  have hBridge1 : q11EdgeS001G000082F00AtanP6 = N3.frac (144600403071082892542623758619170418104202863385304403161083292966887300686521764859210024457293346173937411289175145142290961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d0de82c647c66f8e
  have hBridge2 : q11EdgeS001G000082F00AtanP5 = N3.frac (199591137350409243596321125615872109326940271521755634690870730698241374656770723610490550503075791559449) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_93a4d7ad5bd841cb
  have hBridge3 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26916223467 : Int) * (26916223467 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (724483085725481500089 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G000082F00AtanDown ^ 2) = (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanDown) := pow_two q11EdgeS001G000082F00AtanDown
  have hBridge10 : (q11EdgeS001G000082F00AtanDown ^ 2) = N3.frac (724483085725481500089) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (199591137350409243596321125615872109326940271521755634690870730698241374656770723610490550503075791559449 : Int) * (724483085725481500089 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (144600403071082892542623758619170418104202863385304403161083292966887300686521764859210024457293346173937411289175145142290961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G000082F00AtanP5 * (q11EdgeS001G000082F00AtanDown ^ 2)) = N3.frac (144600403071082892542623758619170418104202863385304403161083292966887300686521764859210024457293346173937411289175145142290961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (144600403071082892542623758619170418104202863385304403161083292966887300686521764859210024457293346173937411289175145142290961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (144600403071082892542623758619170418104202863385304403161083292966887300686521764859210024457293346173937411289175145142290961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G000082F00AtanP5 * (q11EdgeS001G000082F00AtanDown ^ 2)) = q11EdgeS001G000082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G000082F00AtanDown ^ 2) 5 q11EdgeS001G000082F00AtanP5 q11EdgeS001G000082F00AtanP6 q11EdgeS001G000082F00AtanP5_exact hBridge19
def q11EdgeS001G000082F00AtanSeries : QI := ⟨((60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171 : Rat) / (715 * 2 ^ 520)), ((60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G000082F00AtanShifted : QI := ⟨((60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171 : Rat) / (715 * 2 ^ 520)), ((60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G000082F00AtanPositive : QI := ⟨((72382493185774994675498938590715346677079333078959646457009134564271752894488299809269258348743337623370076511060870688337050260126116365820945360274753390313522530186531239 : Rat) / (13637542724609375 * 2 ^ 520)), ((72382493185817567654971573686441246493767520536368797810148972022229521705594944438343220700361998392146579918468885386635859514991208057419356416976234465089694711803702873 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS001G000082F00AtanValue : QI := ⟨((425049494387 : Rat) / 274877906944), ((850098988775 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_1cd2bdd71be6333b : q11EdgeS001G000082F00AtanSeries.lo = N3.frac (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_964fd1b93c7882b1 : q11EdgeS001G000082F00AtanSeries.hi = N3.frac (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F00AtanSeries_exact : atser q11EdgeS001G000082F00AtanRatio = q11EdgeS001G000082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G000082F00AtanRatio q11EdgeS001G000082F00AtanDown q11EdgeS001G000082F00AtanUp q11EdgeS001G000082F00AtanH0 q11EdgeS001G000082F00AtanP6 q11EdgeS001G000082F00AtanSeries
    q11EdgeS001G000082F00AtanDown_exact q11EdgeS001G000082F00AtanUp_exact q11EdgeS001G000082F00AtanH0_exact q11EdgeS001G000082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F00AtanDown = N3.frac (26916223467) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G000082F00AtanUp = N3.frac (6729055867) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G000082F00AtanH0 = N3.frac (141995382906096499768289942132500522712685559946651007962720677708101975330499768667104091863460431511379677234454140795011) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b4a87c936d5eb9cf
  have hBridge7 : q11EdgeS001G000082F00AtanP6 = N3.frac (144600403071082892542623758619170418104202863385304403161083292966887300686521764859210024457293346173937411289175145142290961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d0de82c647c66f8e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26916223467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26916223467 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G000082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (26916223467 : Int) * (141995382906096499768289942132500522712685559946651007962720677708101975330499768667104091863460431511379677234454140795011 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (3821979457582725264429805802886882592828953567228083128585386166492958164419852954235578468346997426472543945924900205401997114723137 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanH0) = N3.frac (3821979457582725264429805802886882592828953567228083128585386166492958164419852954235578468346997426472543945924900205401997114723137) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26916223467 : Int) * (144600403071082892542623758619170418104202863385304403161083292966887300686521764859210024457293346173937411289175145142290961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3892096762479540221358008909497058323848546762780125439302779111296968016682842337909724811379043103589888813530926764752063018610181787 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanP6) = N3.frac (3892096762479540221358008909497058323848546762780125439302779111296968016682842337909724811379043103589888813530926764752063018610181787) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3892096762479540221358008909497058323848546762780125439302779111296968016682842337909724811379043103589888813530926764752063018610181787 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3892096762479540221358008909497058323848546762780125439302779111296968016682842337909724811379043103589888813530926764752063018610181787 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanP6) / (13 : Rat)) = N3.frac (3892096762479540221358008909497058323848546762780125439302779111296968016682842337909724811379043103589888813530926764752063018610181787) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((3821979457582725264429805802886882592828953567228083128585386166492958164419852954235578468346997426472543945924900205401997114723137 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3892096762479540221358008909497058323848546762780125439302779111296968016682842337909724811379043103589888813530926764752063018610181787 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanH0) - ((q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanP6) / (13 : Rat))) = N3.frac (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((3821979457582725264429805802886882592828953567228083128585386166492958164419852954235578468346997426472543945924900205401997114723137 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3892096762479540221358008909497058323848546762780125439302779111296968016682842337909724811379043103589888813530926764752063018610181787 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (60066365428010135744254766657377779383034113405910211966522164871633111137792340148388345342472786226338129428548230143102417051593758576020135883335891921741 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanH0) + ((q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanP6) / (13 : Rat))) = N3.frac (60066365428010135744254766657377779383034113405910211966522164871633111137792340148388345342472786226338129428548230143102417051593758576020135883335891921741) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6729055867 : Int) * 1099511627776 - (26916223467 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G000082F00AtanUp - q11EdgeS001G000082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((60066365428010135744254766657377779383034113405910211966522164871633111137792340148388345342472786226338129428548230143102417051593758576020135883335891921741 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanH0) + ((q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G000082F00AtanUp - q11EdgeS001G000082F00AtanDown)) = N3.frac (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G000082F00AtanSeries.lo = N3.frac (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cd2bdd71be6333b
  have hBridge52 : q11EdgeS001G000082F00AtanSeries.hi = N3.frac (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_964fd1b93c7882b1
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanH0) - ((q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanP6) / (13 : Rat))) = q11EdgeS001G000082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanH0) + ((q11EdgeS001G000082F00AtanDown * q11EdgeS001G000082F00AtanP6) / (13 : Rat))) + (q11EdgeS001G000082F00AtanUp - q11EdgeS001G000082F00AtanDown)) = q11EdgeS001G000082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8a623d26fab41a63 : q11EdgeS001G000082F00AtanShifted.lo = N3.frac (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_918c4f4cffe29b69 : q11EdgeS001G000082F00AtanShifted.hi = N3.frac (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F00AtanShifted_exact : atanS q11EdgeS001G000082F00AtanReduced = q11EdgeS001G000082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G000082F00AtanReduced q11EdgeS001G000082F00AtanRatio q11EdgeS001G000082F00AtanIndex q11EdgeS001G000082F00AtanSeries q11EdgeS001G000082F00AtanShifted
    q11EdgeS001G000082F00AtanIndex_exact q11EdgeS001G000082F00AtanRatio_exact q11EdgeS001G000082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F00AtanSeries.lo = N3.frac (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1cd2bdd71be6333b
  have hBridge5 : q11EdgeS001G000082F00AtanSeries.hi = N3.frac (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_964fd1b93c7882b1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G000082F00AtanSeries.lo) = N3.frac (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G000082F00AtanSeries.hi) = N3.frac (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G000082F00AtanShifted.lo = N3.frac (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a623d26fab41a63
  have hBridge17 : q11EdgeS001G000082F00AtanShifted.hi = N3.frac (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_918c4f4cffe29b69
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G000082F00AtanSeries.lo) = q11EdgeS001G000082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G000082F00AtanSeries.hi) = q11EdgeS001G000082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G000082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_28639d5e97cf07b4 : q11EdgeS001G000082F00AtanPositive.lo = N3.frac (72382493185774994675498938590715346677079333078959646457009134564271752894488299809269258348743337623370076511060870688337050260126116365820945360274753390313522530186531239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b1c023653ddbf801 : q11EdgeS001G000082F00AtanPositive.hi = N3.frac (72382493185817567654971573686441246493767520536368797810148972022229521705594944438343220700361998392146579918468885386635859514991208057419356416976234465089694711803702873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G000082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G000082F00AtanPositive_exact : atanP q11EdgeS001G000082F00AtanMagnitude = q11EdgeS001G000082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G000082F00AtanMagnitude q11EdgeS001G000082F00AtanReduced q11EdgeS001G000082F00AtanShifted q11EdgeS001G000082F00AtanPositive
    q11EdgeS001G000082F00AtanReduced_exact q11EdgeS001G000082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F00AtanMagnitude = N3.frac (1211140727151328014647) (29648921975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29648921975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29648921974999999999 rfl
  have hInt7 : (1 : Int) * 29648921975000000000 < (1211140727151328014647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1181491805176328014646 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G000082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G000082F00AtanShifted.lo = N3.frac (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8a623d26fab41a63
  have hBridge24 : q11EdgeS001G000082F00AtanShifted.hi = N3.frac (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_918c4f4cffe29b69
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (60066365430242185957730701102815621402336227314520459638527619244497408363924480941644477760858805090028526187927506398854222786964003878630827007329889397581 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72382493185774994675498938590715346677079333078959646457009134564271752894488299809269258348743337623370076511060870688337050260126116365820945360274753390313522530186531239 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082F00AtanShifted.hi) = N3.frac (72382493185774994675498938590715346677079333078959646457009134564271752894488299809269258348743337623370076511060870688337050260126116365820945360274753390313522530186531239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (60066365428010135743826636013505029958684732425865535550898824727727297339469034446145678860637673569168059699296535401707529282105356631897408951288771925171 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (72382493185817567654971573686441246493767520536368797810148972022229521705594944438343220700361998392146579918468885386635859514991208057419356416976234465089694711803702873 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082F00AtanShifted.lo) = N3.frac (72382493185817567654971573686441246493767520536368797810148972022229521705594944438343220700361998392146579918468885386635859514991208057419356416976234465089694711803702873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G000082F00AtanPositive.lo = N3.frac (72382493185774994675498938590715346677079333078959646457009134564271752894488299809269258348743337623370076511060870688337050260126116365820945360274753390313522530186531239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28639d5e97cf07b4
  have hBridge46 : q11EdgeS001G000082F00AtanPositive.hi = N3.frac (72382493185817567654971573686441246493767520536368797810148972022229521705594944438343220700361998392146579918468885386635859514991208057419356416976234465089694711803702873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1c023653ddbf801
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (72382493185774994675498938590715346677079333078959646457009134564271752894488299809269258348743337623370076511060870688337050260126116365820945360274753390313522530186531239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72382493185774994675498938590715346677079333078959646457009134564271752894488299809269258348743337623370076511060870688337050260126116365820945360274753390313522530186531239 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G000082F00AtanShifted.hi) = q11EdgeS001G000082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (72382493185817567654971573686441246493767520536368797810148972022229521705594944438343220700361998392146579918468885386635859514991208057419356416976234465089694711803702873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (72382493185817567654971573686441246493767520536368797810148972022229521705594944438343220700361998392146579918468885386635859514991208057419356416976234465089694711803702873 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G000082F00AtanShifted.lo) = q11EdgeS001G000082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G000082F00AtanValue_exact : atanI q11EdgeS001G000082F00AtanArgument = q11EdgeS001G000082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G000082F00AtanArgument q11EdgeS001G000082F00AtanMagnitude q11EdgeS001G000082F00AtanPositive q11EdgeS001G000082F00AtanValue
    q11EdgeS001G000082F00AtanMagnitude_exact q11EdgeS001G000082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F00AtanArgument = N3.frac (1211140727151328014647) (29648921975000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (29648921975000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29648921974999999999 rfl
  have hInt7 : (0 : Int) * 29648921975000000000 ≤ (1211140727151328014647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1211140727151328014647 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G000082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G000082F00AtanPositive.lo = N3.frac (72382493185774994675498938590715346677079333078959646457009134564271752894488299809269258348743337623370076511060870688337050260126116365820945360274753390313522530186531239) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_28639d5e97cf07b4
  have hBridge10 : q11EdgeS001G000082F00AtanPositive.hi = N3.frac (72382493185817567654971573686441246493767520536368797810148972022229521705594944438343220700361998392146579918468885386635859514991208057419356416976234465089694711803702873) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1c023653ddbf801
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1700197977548 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (72382493185774994675498938590715346677079333078959646457009134564271752894488299809269258348743337623370076511060870688337050260126116365820945360274753390313522530186531239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20859144947908896817892756931058971162406660531964944414486023076754232481229563941199023425325681657198697391484320145858076150202904656750798118576141749843059503964094464 rfl
  have hInt13 : (72382493185774994675498938590715346677079333078959646457009134564271752894488299809269258348743337623370076511060870688337050260126116365820945360274753390313522530186531239 : Int) * 1099511627776 < ((1700197977548 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 25950340745005931923295855733575696714291320726450882075125043487020480807357282193631738894934747790058982191539788869573730618403256463911799825951935050156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS001G000082F00AtanPositive.lo) = N3.frac (1700197977548) 1099511627776 := root129_rdn_cert (1700197977548 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1700197977550 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (72382493185817567654971573686441246493767520536368797810148972022229521705594944438343220700361998392146579918468885386635859514991208057419356416976234465089694711803702873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20859145214225316226353832035553304012671355203084809876079306677930623235322798532742831399670069630737755723517512989676882490459067785089890011255115218188546876477800447 rfl
  have hInt17 : (72382493185817567654971573686441246493767520536368797810148972022229521705594944438343220700361998392146579918468885386635859514991208057419356416976234465089694711803702873 : Int) * 1099511627776 ≤ (1700197977550 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 25950340478689512514834780629081363864026626055331016613531759885844090053264047602087930920590359816519923859506596025754924278147093335572707933272961581811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS001G000082F00AtanPositive.hi) = N3.frac (1700197977550) 1099511627776 := root129_rup_cert (1700197977550 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G000082F00AtanValue.lo = N3.frac (425049494387) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G000082F00AtanValue.hi = N3.frac (850098988775) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700197977548 : Int) * 274877906944 = (425049494387 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G000082F00AtanPositive.lo) = q11EdgeS001G000082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700197977550 : Int) * 549755813888 = (850098988775 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G000082F00AtanPositive.hi) = q11EdgeS001G000082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G000082F00 : EV := ⟨⟨((332765209739 : Rat) / 1099511627776), ((332765209743 : Rat) / 1099511627776)⟩, ⟨((2344963368857 : Rat) / 2199023255552), ((2344963368859 : Rat) / 2199023255552)⟩, ⟨((425049494387 : Rat) / 274877906944), ((850098988775 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G000082F00AtU_exact : edge q11EdgeS001G000082F00U q11EdgeS001G000082Y = q11EdgeS001G000082F00 := by
  refine q11Edge082_exact q11EdgeS001G000082F00U q11EdgeS001G000082Y q11EdgeS001G000082F00LogArgument q11EdgeS001G000082F00AtanArgument q11EdgeS001G000082F00LogValue q11EdgeS001G000082F00AtanValue q11EdgeS001G000082F00
    q11EdgeS001G000082F00LogArgument_exact q11EdgeS001G000082F00AtanArgument_exact q11EdgeS001G000082F00LogValue_exact q11EdgeS001G000082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G000082F00U = N3.frac (3633422181453984043941) (1251206922395609045000) := rfl
  have hBridge5 : q11EdgeS001G000082Y = N3.frac (17789353185000000) (250241384479121809) := rfl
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
  have hInt17 : 0 < (1251206922395609045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1251206922395609044999 rfl
  have hInt18 : (0 : Int) * 1251206922395609045000 ≤ (3633422181453984043941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3633422181453984043941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G000082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250241384479121809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250241384479121808 rfl
  have hInt22 : (0 : Int) * 250241384479121809 ≤ (17789353185000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17789353185000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G000082F00LogValue.lo = N3.frac (2344963368857) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G000082F00LogValue.hi = N3.frac (2344963368859) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2344963368857 : Int) * (2199023255552 : Int) = (2344963368857 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F00LogValue.lo) = N3.frac (2344963368857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2344963368859 : Int) * (2199023255552 : Int) = (2344963368859 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F00LogValue.hi) = N3.frac (2344963368859) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G000082F00AtanValue.lo = N3.frac (425049494387) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G000082F00AtanValue.hi = N3.frac (850098988775) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2344963368857 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (145940113305 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F00LogValue.lo) - (1 : Rat)) = N3.frac (145940113305) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (550286623971118164201143533568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3633422181453984043941 : Int) * (145940113305 : Int) * (550286623971118164201143533568000 : Int) = (106052408969258940203282327747001 : Int) * 1251206922395609045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F00LogValue.lo) - (1 : Rat))) = N3.frac (106052408969258940203282327747001) (550286623971118164201143533568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1074778562443590164455358464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (17789353185000000 : Int) * (425049494387 : Int) * (1074778562443590164455358464 : Int) = (118146180886812782384296875 : Int) * 250241384479121809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G000082Y * q11EdgeS001G000082F00AtanValue.lo) = N3.frac (118146180886812782384296875) (1074778562443590164455358464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (550286623971118164201143533568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1074778562443590164455358464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (550286623971118164201143533568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((106052408969258940203282327747001 : Int) * 1074778562443590164455358464 + (118146180886812782384296875 : Int) * 550286623971118164201143533568000) * (550286623971118164201143533568000 : Int) = (166543253583307084784042327747001 : Int) * 550286623971118164201143533568000 * 1074778562443590164455358464 := rfl
  have hBridge57 : ((q11EdgeS001G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F00AtanValue.lo)) = N3.frac (166543253583307084784042327747001) (550286623971118164201143533568000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2344963368859 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (145940113307 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F00LogValue.hi) - (1 : Rat)) = N3.frac (145940113307) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1251206922395609045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3633422181453984043941 : Int) * (145940113307 : Int) * (2751433119855590821005717667840000 : Int) = (530262044853561545379319606822887 : Int) * 1251206922395609045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F00LogValue.hi) - (1 : Rat))) = N3.frac (530262044853561545379319606822887) (2751433119855590821005717667840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250241384479121809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (17789353185000000 : Int) * (850098988775 : Int) * (2149557124887180328910716928 : Int) = (236292361773903523412109375 : Int) * 250241384479121809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G000082Y * q11EdgeS001G000082F00AtanValue.hi) = N3.frac (236292361773903523412109375) (2149557124887180328910716928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149557124887180328910716928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2751433119855590821005717667840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((530262044853561545379319606822887 : Int) * 2149557124887180328910716928 + (236292361773903523412109375 : Int) * 2751433119855590821005717667840000) * (2751433119855590821005717667840000 : Int) = (832716267924158055346819606822887 : Int) * 2751433119855590821005717667840000 * 2149557124887180328910716928 := rfl
  have hBridge77 : ((q11EdgeS001G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F00AtanValue.hi)) = N3.frac (832716267924158055346819606822887) (2751433119855590821005717667840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (550286623971118164201143533568000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (332765209739 : Int) * 550286623971118164201143533568000 ≤ (166543253583307084784042327747001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 177756623429451878990053193547776 rfl
  have hInt80 : (166543253583307084784042327747001 : Int) * 1099511627776 < ((332765209739 : Int)+1) * 550286623971118164201143533568000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372530000541666285211090340020223 rfl
  have hBridge81 : (rdn ((q11EdgeS001G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F00AtanValue.lo))) = N3.frac (332765209739) 1099511627776 := root129_rdn_cert (332765209739 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2751433119855590821005717667840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((332765209743 : Int)-1) * 2751433119855590821005717667840000 < (832716267924158055346819606822887 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1015655645386707002452113004429311 rfl
  have hInt84 : (832716267924158055346819606822887 : Int) * 1099511627776 ≤ (332765209743 : Int) * 2751433119855590821005717667840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1735777474468883818553604663410688 rfl
  have hBridge85 : (rup ((q11EdgeS001G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F00AtanValue.hi))) = N3.frac (332765209743) 1099511627776 := root129_rup_cert (332765209743 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G000082F00.g.lo = N3.frac (332765209739) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (332765209739 : Int) * 1099511627776 = (332765209739 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F00AtanValue.lo))) = q11EdgeS001G000082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G000082F00.g.hi = N3.frac (332765209743) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (332765209743 : Int) * 1099511627776 = (332765209743 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G000082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G000082Y * q11EdgeS001G000082F00AtanValue.hi))) = q11EdgeS001G000082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G000082F00.l.lo = N3.frac (2344963368857) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2344963368857 : Int) * 2199023255552 = (2344963368857 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F00LogValue.lo) = q11EdgeS001G000082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G000082F00.l.hi = N3.frac (2344963368859) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2344963368859 : Int) * 2199023255552 = (2344963368859 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G000082F00LogValue.hi) = q11EdgeS001G000082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G000082F00.a.lo = N3.frac (425049494387) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (425049494387 : Int) * 274877906944 = (425049494387 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G000082F00AtanValue.lo = q11EdgeS001G000082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G000082F00.a.hi = N3.frac (850098988775) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (850098988775 : Int) * 549755813888 = (850098988775 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G000082F00AtanValue.hi = q11EdgeS001G000082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G000082F00_exact : edge (q11EdgeS001G000082X + frequencyEdge 0) q11EdgeS001G000082Y = q11EdgeS001G000082F00 := by
  rw [q11EdgeS001G000082F00U_exact]
  exact q11EdgeS001G000082F00AtU_exact

end Li2Lean.P0.Q11Data
end
