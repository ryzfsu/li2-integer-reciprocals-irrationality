/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G023.Coordinates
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
def q11EdgeS002G023082P03U : Rat := ((2220617867097049151271 : Rat) / 1257910388161701301250)
def q11EdgeS002G023082P03LogArgument : Rat := ((4982997294869120089944961505676421440915441 : Rat) / 1582338544645122037217132080825943251562500)
def q11EdgeS002G023082P03AtanArgument : Rat := ((740205955699016383757 : Rat) / 75904606212500000000)
theorem q11EdgeS002G023082P03U_exact : q11EdgeS002G023082X - pinnedEdge 3 = q11EdgeS002G023082P03U := by
  have hBridge1 : q11EdgeS002G023082X = N3.frac (12027247438792449858209) (5031641552646805205000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5031641552646805205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1257910388161701301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12027247438792449858209 : Int) * 32 - (20 : Int) * 5031641552646805205000) * (1257910388161701301250 : Int) = (2220617867097049151271 : Int) * 5031641552646805205000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G023082X - pinnedEdge 3) = N3.frac (2220617867097049151271) (1257910388161701301250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G023082P03U = N3.frac (2220617867097049151271) (1257910388161701301250) := rfl
  have hInt9 : (1257910388161701301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1257910388161701301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2220617867097049151271 : Int) * 1257910388161701301250 = (2220617867097049151271 : Int) * 1257910388161701301250 := rfl
  have hBridge12 : (q11EdgeS002G023082X - pinnedEdge 3) = q11EdgeS002G023082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G023082P03LogArgument_exact : q11EdgeS002G023082P03U ^ 2 + q11EdgeS002G023082Y ^ 2 = q11EdgeS002G023082P03LogArgument := by
  have hBridge1 : q11EdgeS002G023082P03U = N3.frac (2220617867097049151271) (1257910388161701301250) := rfl
  have hInt2 : (1257910388161701301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1257910388161701301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1582338544645122037217132080825943251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2220617867097049151271 : Int) * (2220617867097049151271 : Int) * (1582338544645122037217132080825943251562500 : Int) = (4931143711670647847588555255676421440915441 : Int) * 1257910388161701301250 * 1257910388161701301250 := rfl
  have hBridge6 : (q11EdgeS002G023082P03U * q11EdgeS002G023082P03U) = N3.frac (4931143711670647847588555255676421440915441) (1582338544645122037217132080825943251562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03U ^ 2) = (q11EdgeS002G023082P03U * q11EdgeS002G023082P03U) := pow_two q11EdgeS002G023082P03U
  have hBridge8 : (q11EdgeS002G023082P03U ^ 2) = N3.frac (4931143711670647847588555255676421440915441) (1582338544645122037217132080825943251562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt10 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182171054910000000 : Int) * (182171054910000000 : Int) * (1012696668572878103818964531728603681 : Int) = (33186293247022235108100000000000000 : Int) * 1006328310529361041 * 1006328310529361041 := rfl
  have hBridge14 : (q11EdgeS002G023082Y * q11EdgeS002G023082Y) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G023082Y ^ 2) = (q11EdgeS002G023082Y * q11EdgeS002G023082Y) := pow_two q11EdgeS002G023082Y
  have hBridge16 : (q11EdgeS002G023082Y ^ 2) = N3.frac (33186293247022235108100000000000000) (1012696668572878103818964531728603681) := hBridge15.trans hBridge14
  have hInt17 : (1582338544645122037217132080825943251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1012696668572878103818964531728603681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1582338544645122037217132080825943251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4931143711670647847588555255676421440915441 : Int) * 1012696668572878103818964531728603681 + (33186293247022235108100000000000000 : Int) * 1582338544645122037217132080825943251562500) * (1582338544645122037217132080825943251562500 : Int) = (4982997294869120089944961505676421440915441 : Int) * 1582338544645122037217132080825943251562500 * 1012696668572878103818964531728603681 := rfl
  have hBridge21 : ((q11EdgeS002G023082P03U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = N3.frac (4982997294869120089944961505676421440915441) (1582338544645122037217132080825943251562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G023082P03LogArgument = N3.frac (4982997294869120089944961505676421440915441) (1582338544645122037217132080825943251562500) := rfl
  have hInt23 : (1582338544645122037217132080825943251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1582338544645122037217132080825943251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4982997294869120089944961505676421440915441 : Int) * 1582338544645122037217132080825943251562500 = (4982997294869120089944961505676421440915441 : Int) * 1582338544645122037217132080825943251562500 := rfl
  have hBridge26 : ((q11EdgeS002G023082P03U ^ 2) + (q11EdgeS002G023082Y ^ 2)) = q11EdgeS002G023082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G023082P03AtanArgument_exact : q11EdgeS002G023082P03U / q11EdgeS002G023082Y = q11EdgeS002G023082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G023082P03U = N3.frac (2220617867097049151271) (1257910388161701301250) := rfl
  have hBridge2 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
  have hInt3 : (1257910388161701301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (75904606212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (182171054910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2220617867097049151271 : Int) * 1006328310529361041 * (75904606212500000000 : Int) = (740205955699016383757 : Int) * 1257910388161701301250 * (182171054910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G023082P03U / q11EdgeS002G023082Y) = N3.frac (740205955699016383757) (75904606212500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G023082P03AtanArgument = N3.frac (740205955699016383757) (75904606212500000000) := rfl
  have hInt10 : (75904606212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (75904606212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (740205955699016383757 : Int) * 75904606212500000000 = (740205955699016383757 : Int) * 75904606212500000000 := rfl
  have hBridge13 : (q11EdgeS002G023082P03U / q11EdgeS002G023082Y) = q11EdgeS002G023082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G023082P03LogK : Int := 2
def q11EdgeS002G023082P03LogDown : Rat := ((432813784179 : Rat) / 549755813888)
def q11EdgeS002G023082P03LogUp : Rat := ((865627568359 : Rat) / 1099511627776)
def q11EdgeS002G023082P03LogY : Rat := ((-116942029709 : Rat) / 982569598067)
theorem q11EdgeS002G023082P03LogK_exact : logRed q11EdgeS002G023082P03LogArgument = q11EdgeS002G023082P03LogK := by
  have hBridge1 : q11EdgeS002G023082P03LogArgument = N3.frac (4982997294869120089944961505676421440915441) (1582338544645122037217132080825943251562500) := rfl
  have hInt2 : (1582338544645122037217132080825943251562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-361774040579541570051022969785464616270839 : Int) * 4982997294869120089944961505676421440915441 + (1139275202302570835026443899022559648105762 : Int) * 1582338544645122037217132080825943251562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G023082P03LogArgument.num = (4982997294869120089944961505676421440915441 : Int) ∧ q11EdgeS002G023082P03LogArgument.den = (1582338544645122037217132080825943251562500 : Nat) := N3.canonical hInt2 (-361774040579541570051022969785464616270839) (1139275202302570835026443899022559648105762) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4982997294869120089944961505676421440915441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4982997294869120089944961505676421440915441 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4982997294869120089944961505676421440915441 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1582338544645122037217132080825943251562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1582338544645122037217132080825943251562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1582338544645122037217132080825943251562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1582338544645122037217132080825943251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3164677089290244074434264161651886503125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4982997294869120089944961505676421440915441 : Int) * 1 * (3164677089290244074434264161651886503125000 : Int) = (4982997294869120089944961505676421440915441 : Int) * 1582338544645122037217132080825943251562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G023082P03LogArgument / pow2z (1 : Int)) = N3.frac (4982997294869120089944961505676421440915441) (3164677089290244074434264161651886503125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3164677089290244074434264161651886503125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3164677089290244074434264161651886503124999 rfl
  have hInt41 : (4 : Int) * 3164677089290244074434264161651886503125000 < (4982997294869120089944961505676421440915441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2290283527446383972097827870421718310246322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G023082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G023082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G023082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4982997294869120089944961505676421440915441 : Int) - (Nat.log2 1582338544645122037217132080825943251562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G023082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G023082P03LogDown_exact : rdn (q11EdgeS002G023082P03LogArgument / pow2z q11EdgeS002G023082P03LogK) = q11EdgeS002G023082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G023082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P03LogArgument = N3.frac (4982997294869120089944961505676421440915441) (1582338544645122037217132080825943251562500) := rfl
  have hInt10 : (1582338544645122037217132080825943251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4982997294869120089944961505676421440915441 : Int) * 1 * (6329354178580488148868528323303773006250000 : Int) = (4982997294869120089944961505676421440915441 : Int) * 1582338544645122037217132080825943251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P03LogArgument / pow2z q11EdgeS002G023082P03LogK) = N3.frac (4982997294869120089944961505676421440915441) (6329354178580488148868528323303773006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6329354178580488148868528323303773006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (865627568358 : Int) * 6329354178580488148868528323303773006250000 ≤ (4982997294869120089944961505676421440915441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3776438482507273820446110076536905245389216 rfl
  have hInt18 : (4982997294869120089944961505676421440915441 : Int) * 1099511627776 < ((865627568358 : Int)+1) * 6329354178580488148868528323303773006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2552915696073214328422418246766867760860783 rfl
  have hBridge19 : (rdn (q11EdgeS002G023082P03LogArgument / pow2z q11EdgeS002G023082P03LogK)) = N3.frac (865627568358) 1099511627776 := root129_rdn_cert (865627568358 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P03LogDown = N3.frac (432813784179) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865627568358 : Int) * 549755813888 = (432813784179 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G023082P03LogArgument / pow2z q11EdgeS002G023082P03LogK)) = q11EdgeS002G023082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P03LogUp_exact : rup (q11EdgeS002G023082P03LogArgument / pow2z q11EdgeS002G023082P03LogK) = q11EdgeS002G023082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G023082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G023082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G023082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P03LogArgument = N3.frac (4982997294869120089944961505676421440915441) (1582338544645122037217132080825943251562500) := rfl
  have hInt10 : (1582338544645122037217132080825943251562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6329354178580488148868528323303773006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4982997294869120089944961505676421440915441 : Int) * 1 * (6329354178580488148868528323303773006250000 : Int) = (4982997294869120089944961505676421440915441 : Int) * 1582338544645122037217132080825943251562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P03LogArgument / pow2z q11EdgeS002G023082P03LogK) = N3.frac (4982997294869120089944961505676421440915441) (6329354178580488148868528323303773006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6329354178580488148868528323303773006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((865627568359 : Int)-1) * 6329354178580488148868528323303773006250000 < (4982997294869120089944961505676421440915441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3776438482507273820446110076536905245389215 rfl
  have hInt18 : (4982997294869120089944961505676421440915441 : Int) * 1099511627776 ≤ (865627568359 : Int) * 6329354178580488148868528323303773006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2552915696073214328422418246766867760860784 rfl
  have hBridge19 : (rup (q11EdgeS002G023082P03LogArgument / pow2z q11EdgeS002G023082P03LogK)) = N3.frac (865627568359) 1099511627776 := root129_rup_cert (865627568359 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G023082P03LogUp = N3.frac (865627568359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (865627568359 : Int) * 1099511627776 = (865627568359 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G023082P03LogArgument / pow2z q11EdgeS002G023082P03LogK)) = q11EdgeS002G023082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G023082P03LogY_exact : logCoordinate q11EdgeS002G023082P03LogDown = q11EdgeS002G023082P03LogY := by
  have hBridge1 : q11EdgeS002G023082P03LogDown = N3.frac (432813784179) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((432813784179 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-116942029709 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G023082P03LogDown - (1 : Rat)) = N3.frac (-116942029709) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((432813784179 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (982569598067 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G023082P03LogDown + (1 : Rat)) = N3.frac (982569598067) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-116942029709 : Int) * 549755813888 * (982569598067 : Int) = (-116942029709 : Int) * 549755813888 * (982569598067 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G023082P03LogDown - (1 : Rat)) / (q11EdgeS002G023082P03LogDown + (1 : Rat))) = N3.frac (-116942029709) (982569598067) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G023082P03LogDown = ((q11EdgeS002G023082P03LogDown - (1 : Rat)) / (q11EdgeS002G023082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G023082P03LogDown = N3.frac (-116942029709) (982569598067) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hInt23 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-116942029709 : Int) * 982569598067 = (-116942029709 : Int) * 982569598067 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G023082P03LogDown = q11EdgeS002G023082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G023082P03LogH0 : Rat := ((2920113583532344176947107199743443084507062591632150314160784316796505656232211103792488220024723489622333715158000121480652 : Rat) / 2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785)
def q11EdgeS002G023082P03LogH1 : Rat := ((1012048814348113653647585130258705429910864963477790376219427043825647717652821145999581720646999107 : Rat) / 3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065)
def q11EdgeS002G023082P03LogH2 : Rat := ((629990029953356961027845921996440067307978714243866147999586383344219780192 : Rat) / 3118050704966827433181924610449727424435323313591931869958456265004533155585)
def q11EdgeS002G023082P03LogH3 : Rat := ((93304343366871332634688907484590151953794448171615 : Rat) / 645931589203062318081602085324762880270431288254853)
def q11EdgeS002G023082P03LogH4 : Rat := ((10742952110313150979123508 : Rat) / 95578858489509047083512411)
def q11EdgeS002G023082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P03LogP1 : Rat := ((13675438312460638624681 : Rat) / 965443015045545930136489)
def q11EdgeS002G023082P03LogP2 : Rat := ((187017613037916279536111260299492003182351761 : Rat) / 932080215300234225225977035100667936898169247121)
def q11EdgeS002G023082P03LogP3 : Rat := ((2557547830443658533877546725905812170076914787148943622438198413241 : Rat) / 899870333323759720976024418600209934901969210271841809511819989900298169)
def q11EdgeS002G023082P03LogP4 : Rat := ((34975587586399793186806194661125848624033268258904530954159322676035517338186730739801121 : Rat) / 868773527754130987488114786920428939588863340352689626496178632754505517849398020985903966788641)
def q11EdgeS002G023082P03LogP5 : Rat := ((478306490479874448458935064381483526950209216475630238694871631646229821133422575393275018994293406044902067401 : Rat) / 838751334026703497664973553747139616798233154937542860378508730686606913692428482222276534628594434337037814304144821449)
def q11EdgeS002G023082P03LogP6 : Rat := ((6541050905007064741355835123810403675814348397183136952436097308441904343094276091964650065638642991841351591171552447170930204124081 : Rat) / 809766616796214424958184714090277801891243897840176006371190036732970418497506265119784237979850038495442153650430249862236761719137075104752561)
theorem q11EdgeS002G023082P03LogH6_exact : hsum (q11EdgeS002G023082P03LogY ^ 2) 6 0 = q11EdgeS002G023082P03LogH6 := by
  have hBridge1 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hInt2 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116942029709 : Int) * (-116942029709 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 982569598067 * 982569598067 := rfl
  have hBridge6 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03LogY ^ 2) = (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) := pow_two q11EdgeS002G023082P03LogY
  have hBridge8 : (q11EdgeS002G023082P03LogY ^ 2) = N3.frac (13675438312460638624681) (965443015045545930136489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G023082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G023082P03LogH5_exact : hsum (q11EdgeS002G023082P03LogY ^ 2) 5 1 = q11EdgeS002G023082P03LogH5 := by
  have hBridge1 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hInt2 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116942029709 : Int) * (-116942029709 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 982569598067 * 982569598067 := rfl
  have hBridge6 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03LogY ^ 2) = (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) := pow_two q11EdgeS002G023082P03LogY
  have hBridge8 : (q11EdgeS002G023082P03LogY ^ 2) = N3.frac (13675438312460638624681) (965443015045545930136489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13675438312460638624681 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 965443015045545930136489 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH6)) = q11EdgeS002G023082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P03LogY ^ 2) 5 0 q11EdgeS002G023082P03LogH6 q11EdgeS002G023082P03LogH5 q11EdgeS002G023082P03LogH6_exact hBridge32
theorem q11EdgeS002G023082P03LogH4_exact : hsum (q11EdgeS002G023082P03LogY ^ 2) 4 2 = q11EdgeS002G023082P03LogH4 := by
  have hBridge1 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hInt2 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116942029709 : Int) * (-116942029709 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 982569598067 * 982569598067 := rfl
  have hBridge6 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03LogY ^ 2) = (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) := pow_two q11EdgeS002G023082P03LogY
  have hBridge8 : (q11EdgeS002G023082P03LogY ^ 2) = N3.frac (13675438312460638624681) (965443015045545930136489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P03LogH4 = N3.frac (10742952110313150979123508) (95578858489509047083512411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10619873165501005231501379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13675438312460638624681 : Int) * (1 : Int) * (10619873165501005231501379 : Int) = (13675438312460638624681 : Int) * 965443015045545930136489 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH5) = N3.frac (13675438312460638624681) (10619873165501005231501379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10619873165501005231501379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (95578858489509047083512411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10619873165501005231501379 + (13675438312460638624681 : Int) * 9) * (95578858489509047083512411 : Int) = (10742952110313150979123508 : Int) * 9 * 10619873165501005231501379 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH5)) = N3.frac (10742952110313150979123508) (95578858489509047083512411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (95578858489509047083512411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95578858489509047083512411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10742952110313150979123508 : Int) * 95578858489509047083512411 = (10742952110313150979123508 : Int) * 95578858489509047083512411 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH5)) = q11EdgeS002G023082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P03LogY ^ 2) 4 1 q11EdgeS002G023082P03LogH5 q11EdgeS002G023082P03LogH4 q11EdgeS002G023082P03LogH5_exact hBridge32
theorem q11EdgeS002G023082P03LogH3_exact : hsum (q11EdgeS002G023082P03LogY ^ 2) 3 3 = q11EdgeS002G023082P03LogH3 := by
  have hBridge1 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hInt2 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116942029709 : Int) * (-116942029709 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 982569598067 * 982569598067 := rfl
  have hBridge6 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03LogY ^ 2) = (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) := pow_two q11EdgeS002G023082P03LogY
  have hBridge8 : (q11EdgeS002G023082P03LogY ^ 2) = N3.frac (13675438312460638624681) (965443015045545930136489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P03LogH3 = N3.frac (93304343366871332634688907484590151953794448171615) (645931589203062318081602085324762880270431288254853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P03LogH4 = N3.frac (10742952110313150979123508) (95578858489509047083512411) := rfl
  have hInt19 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95578858489509047083512411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (92275941314723188297371726474966125752918755464979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13675438312460638624681 : Int) * (10742952110313150979123508 : Int) * (92275941314723188297371726474966125752918755464979 : Int) = (146914578878306333902454429946289457267956100948 : Int) * 965443015045545930136489 * 95578858489509047083512411 := rfl
  have hBridge23 : ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH4) = N3.frac (146914578878306333902454429946289457267956100948) (92275941314723188297371726474966125752918755464979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (92275941314723188297371726474966125752918755464979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (645931589203062318081602085324762880270431288254853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 92275941314723188297371726474966125752918755464979 + (146914578878306333902454429946289457267956100948 : Int) * 7) * (645931589203062318081602085324762880270431288254853 : Int) = (93304343366871332634688907484590151953794448171615 : Int) * 7 * 92275941314723188297371726474966125752918755464979 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH4)) = N3.frac (93304343366871332634688907484590151953794448171615) (645931589203062318081602085324762880270431288254853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (645931589203062318081602085324762880270431288254853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (645931589203062318081602085324762880270431288254853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (93304343366871332634688907484590151953794448171615 : Int) * 645931589203062318081602085324762880270431288254853 = (93304343366871332634688907484590151953794448171615 : Int) * 645931589203062318081602085324762880270431288254853 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH4)) = q11EdgeS002G023082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P03LogY ^ 2) 3 2 q11EdgeS002G023082P03LogH4 q11EdgeS002G023082P03LogH3 q11EdgeS002G023082P03LogH4_exact hBridge32
theorem q11EdgeS002G023082P03LogH2_exact : hsum (q11EdgeS002G023082P03LogY ^ 2) 2 4 = q11EdgeS002G023082P03LogH2 := by
  have hBridge1 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hInt2 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116942029709 : Int) * (-116942029709 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 982569598067 * 982569598067 := rfl
  have hBridge6 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03LogY ^ 2) = (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) := pow_two q11EdgeS002G023082P03LogY
  have hBridge8 : (q11EdgeS002G023082P03LogY ^ 2) = N3.frac (13675438312460638624681) (965443015045545930136489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P03LogH2 = N3.frac (629990029953356961027845921996440067307978714243866147999586383344219780192) (3118050704966827433181924610449727424435323313591931869958456265004533155585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P03LogH3 = N3.frac (93304343366871332634688907484590151953794448171615) (645931589203062318081602085324762880270431288254853) := rfl
  have hInt19 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (645931589203062318081602085324762880270431288254853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (623610140993365486636384922089945484887064662718386373991691253000906631117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13675438312460638624681 : Int) * (93304343366871332634688907484590151953794448171615 : Int) * (623610140993365486636384922089945484887064662718386373991691253000906631117 : Int) = (1275977791998294878292199981298916484182810305095954801579026068662629815 : Int) * 965443015045545930136489 * 645931589203062318081602085324762880270431288254853 := rfl
  have hBridge23 : ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH3) = N3.frac (1275977791998294878292199981298916484182810305095954801579026068662629815) (623610140993365486636384922089945484887064662718386373991691253000906631117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (623610140993365486636384922089945484887064662718386373991691253000906631117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3118050704966827433181924610449727424435323313591931869958456265004533155585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 623610140993365486636384922089945484887064662718386373991691253000906631117 + (1275977791998294878292199981298916484182810305095954801579026068662629815 : Int) * 5) * (3118050704966827433181924610449727424435323313591931869958456265004533155585 : Int) = (629990029953356961027845921996440067307978714243866147999586383344219780192 : Int) * 5 * 623610140993365486636384922089945484887064662718386373991691253000906631117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH3)) = N3.frac (629990029953356961027845921996440067307978714243866147999586383344219780192) (3118050704966827433181924610449727424435323313591931869958456265004533155585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3118050704966827433181924610449727424435323313591931869958456265004533155585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3118050704966827433181924610449727424435323313591931869958456265004533155585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (629990029953356961027845921996440067307978714243866147999586383344219780192 : Int) * 3118050704966827433181924610449727424435323313591931869958456265004533155585 = (629990029953356961027845921996440067307978714243866147999586383344219780192 : Int) * 3118050704966827433181924610449727424435323313591931869958456265004533155585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH3)) = q11EdgeS002G023082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P03LogY ^ 2) 2 3 q11EdgeS002G023082P03LogH3 q11EdgeS002G023082P03LogH2 q11EdgeS002G023082P03LogH3_exact hBridge32
theorem q11EdgeS002G023082P03LogH1_exact : hsum (q11EdgeS002G023082P03LogY ^ 2) 1 5 = q11EdgeS002G023082P03LogH1 := by
  have hBridge1 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hInt2 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116942029709 : Int) * (-116942029709 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 982569598067 * 982569598067 := rfl
  have hBridge6 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03LogY ^ 2) = (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) := pow_two q11EdgeS002G023082P03LogY
  have hBridge8 : (q11EdgeS002G023082P03LogY ^ 2) = N3.frac (13675438312460638624681) (965443015045545930136489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P03LogH1 = N3.frac (1012048814348113653647585130258705429910864963477790376219427043825647717652821145999581720646999107) (3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P03LogH2 = N3.frac (629990029953356961027845921996440067307978714243866147999586383344219780192) (3118050704966827433181924610449727424435323313591931869958456265004533155585) := rfl
  have hInt19 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3118050704966827433181924610449727424435323313591931869958456265004533155585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13675438312460638624681 : Int) * (629990029953356961027845921996440067307978714243866147999586383344219780192 : Int) * (3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065 : Int) = (8615389792092363098812551365610004685727805370433857616340722994193844536766431760862639006118752 : Int) * 965443015045545930136489 * 3118050704966827433181924610449727424435323313591931869958456265004533155585 := rfl
  have hBridge23 : ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH2) = N3.frac (8615389792092363098812551365610004685727805370433857616340722994193844536766431760862639006118752) (3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065 + (8615389792092363098812551365610004685727805370433857616340722994193844536766431760862639006118752 : Int) * 3) * (3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065 : Int) = (1012048814348113653647585130258705429910864963477790376219427043825647717652821145999581720646999107 : Int) * 3 * 3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH2)) = N3.frac (1012048814348113653647585130258705429910864963477790376219427043825647717652821145999581720646999107) (3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1012048814348113653647585130258705429910864963477790376219427043825647717652821145999581720646999107 : Int) * 3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065 = (1012048814348113653647585130258705429910864963477790376219427043825647717652821145999581720646999107 : Int) * 3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH2)) = q11EdgeS002G023082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P03LogY ^ 2) 1 4 q11EdgeS002G023082P03LogH2 q11EdgeS002G023082P03LogH1 q11EdgeS002G023082P03LogH2_exact hBridge32
theorem q11EdgeS002G023082P03LogH0_exact : hsum (q11EdgeS002G023082P03LogY ^ 2) 0 6 = q11EdgeS002G023082P03LogH0 := by
  have hBridge1 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hInt2 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-116942029709 : Int) * (-116942029709 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 982569598067 * 982569598067 := rfl
  have hBridge6 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03LogY ^ 2) = (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) := pow_two q11EdgeS002G023082P03LogY
  have hBridge8 : (q11EdgeS002G023082P03LogY ^ 2) = N3.frac (13675438312460638624681) (965443015045545930136489) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G023082P03LogH0 = N3.frac (2920113583532344176947107199743443084507062591632150314160784316796505656232211103792488220024723489622333715158000121480652) (2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G023082P03LogH1 = N3.frac (1012048814348113653647585130258705429910864963477790376219427043825647717652821145999581720646999107) (3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065) := rfl
  have hInt19 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (13675438312460638624681 : Int) * (1012048814348113653647585130258705429910864963477790376219427043825647717652821145999581720646999107 : Int) * (2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785 : Int) = (13840211129816557537973836009604312301184709773564302949251564967412700287946412892300027536643774644497688594138315159867 : Int) * 965443015045545930136489 * 3010300273668063871646317736679286275675411474322069555809258962494361619348164142716157244922641065 := rfl
  have hBridge23 : ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH1) = N3.frac (13840211129816557537973836009604312301184709773564302949251564967412700287946412892300027536643774644497688594138315159867) (2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785 + (13840211129816557537973836009604312301184709773564302949251564967412700287946412892300027536643774644497688594138315159867 : Int) * 1) * (2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785 : Int) = (2920113583532344176947107199743443084507062591632150314160784316796505656232211103792488220024723489622333715158000121480652 : Int) * 1 * 2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH1)) = N3.frac (2920113583532344176947107199743443084507062591632150314160784316796505656232211103792488220024723489622333715158000121480652) (2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2920113583532344176947107199743443084507062591632150314160784316796505656232211103792488220024723489622333715158000121480652 : Int) * 2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785 = (2920113583532344176947107199743443084507062591632150314160784316796505656232211103792488220024723489622333715158000121480652 : Int) * 2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G023082P03LogY ^ 2) * q11EdgeS002G023082P03LogH1)) = q11EdgeS002G023082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G023082P03LogY ^ 2) 0 5 q11EdgeS002G023082P03LogH1 q11EdgeS002G023082P03LogH0 q11EdgeS002G023082P03LogH1_exact hBridge32
theorem q11EdgeS002G023082P03LogP0_exact : (q11EdgeS002G023082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P03LogP0 := by
  have hBridge1 : q11EdgeS002G023082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G023082P03LogP1_exact : (q11EdgeS002G023082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P03LogP1 := by
  have hBridge1 : q11EdgeS002G023082P03LogP1 = N3.frac (13675438312460638624681) (965443015045545930136489) := rfl
  have hBridge2 : q11EdgeS002G023082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hInt4 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116942029709 : Int) * (-116942029709 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 982569598067 * 982569598067 := rfl
  have hBridge8 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P03LogY ^ 2) = (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) := pow_two q11EdgeS002G023082P03LogY
  have hBridge10 : (q11EdgeS002G023082P03LogY ^ 2) = N3.frac (13675438312460638624681) (965443015045545930136489) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (13675438312460638624681 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 1 * 965443015045545930136489 := rfl
  have hBridge15 : (q11EdgeS002G023082P03LogP0 * (q11EdgeS002G023082P03LogY ^ 2)) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13675438312460638624681 : Int) * 965443015045545930136489 = (13675438312460638624681 : Int) * 965443015045545930136489 := rfl
  have hBridge19 : (q11EdgeS002G023082P03LogP0 * (q11EdgeS002G023082P03LogY ^ 2)) = q11EdgeS002G023082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P03LogY ^ 2) 0 q11EdgeS002G023082P03LogP0 q11EdgeS002G023082P03LogP1 q11EdgeS002G023082P03LogP0_exact hBridge19
theorem q11EdgeS002G023082P03LogP2_exact : (q11EdgeS002G023082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P03LogP2 := by
  have hBridge1 : q11EdgeS002G023082P03LogP2 = N3.frac (187017613037916279536111260299492003182351761) (932080215300234225225977035100667936898169247121) := rfl
  have hBridge2 : q11EdgeS002G023082P03LogP1 = N3.frac (13675438312460638624681) (965443015045545930136489) := rfl
  have hBridge3 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hInt4 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116942029709 : Int) * (-116942029709 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 982569598067 * 982569598067 := rfl
  have hBridge8 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P03LogY ^ 2) = (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) := pow_two q11EdgeS002G023082P03LogY
  have hBridge10 : (q11EdgeS002G023082P03LogY ^ 2) = N3.frac (13675438312460638624681) (965443015045545930136489) := hBridge9.trans hBridge8
  have hInt11 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (932080215300234225225977035100667936898169247121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13675438312460638624681 : Int) * (13675438312460638624681 : Int) * (932080215300234225225977035100667936898169247121 : Int) = (187017613037916279536111260299492003182351761 : Int) * 965443015045545930136489 * 965443015045545930136489 := rfl
  have hBridge15 : (q11EdgeS002G023082P03LogP1 * (q11EdgeS002G023082P03LogY ^ 2)) = N3.frac (187017613037916279536111260299492003182351761) (932080215300234225225977035100667936898169247121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (932080215300234225225977035100667936898169247121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (932080215300234225225977035100667936898169247121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187017613037916279536111260299492003182351761 : Int) * 932080215300234225225977035100667936898169247121 = (187017613037916279536111260299492003182351761 : Int) * 932080215300234225225977035100667936898169247121 := rfl
  have hBridge19 : (q11EdgeS002G023082P03LogP1 * (q11EdgeS002G023082P03LogY ^ 2)) = q11EdgeS002G023082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P03LogY ^ 2) 1 q11EdgeS002G023082P03LogP1 q11EdgeS002G023082P03LogP2 q11EdgeS002G023082P03LogP1_exact hBridge19
theorem q11EdgeS002G023082P03LogP3_exact : (q11EdgeS002G023082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P03LogP3 := by
  have hBridge1 : q11EdgeS002G023082P03LogP3 = N3.frac (2557547830443658533877546725905812170076914787148943622438198413241) (899870333323759720976024418600209934901969210271841809511819989900298169) := rfl
  have hBridge2 : q11EdgeS002G023082P03LogP2 = N3.frac (187017613037916279536111260299492003182351761) (932080215300234225225977035100667936898169247121) := rfl
  have hBridge3 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hInt4 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116942029709 : Int) * (-116942029709 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 982569598067 * 982569598067 := rfl
  have hBridge8 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P03LogY ^ 2) = (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) := pow_two q11EdgeS002G023082P03LogY
  have hBridge10 : (q11EdgeS002G023082P03LogY ^ 2) = N3.frac (13675438312460638624681) (965443015045545930136489) := hBridge9.trans hBridge8
  have hInt11 : (932080215300234225225977035100667936898169247121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (899870333323759720976024418600209934901969210271841809511819989900298169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187017613037916279536111260299492003182351761 : Int) * (13675438312460638624681 : Int) * (899870333323759720976024418600209934901969210271841809511819989900298169 : Int) = (2557547830443658533877546725905812170076914787148943622438198413241 : Int) * 932080215300234225225977035100667936898169247121 * 965443015045545930136489 := rfl
  have hBridge15 : (q11EdgeS002G023082P03LogP2 * (q11EdgeS002G023082P03LogY ^ 2)) = N3.frac (2557547830443658533877546725905812170076914787148943622438198413241) (899870333323759720976024418600209934901969210271841809511819989900298169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (899870333323759720976024418600209934901969210271841809511819989900298169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (899870333323759720976024418600209934901969210271841809511819989900298169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2557547830443658533877546725905812170076914787148943622438198413241 : Int) * 899870333323759720976024418600209934901969210271841809511819989900298169 = (2557547830443658533877546725905812170076914787148943622438198413241 : Int) * 899870333323759720976024418600209934901969210271841809511819989900298169 := rfl
  have hBridge19 : (q11EdgeS002G023082P03LogP2 * (q11EdgeS002G023082P03LogY ^ 2)) = q11EdgeS002G023082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P03LogY ^ 2) 2 q11EdgeS002G023082P03LogP2 q11EdgeS002G023082P03LogP3 q11EdgeS002G023082P03LogP2_exact hBridge19
theorem q11EdgeS002G023082P03LogP4_exact : (q11EdgeS002G023082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P03LogP4 := by
  have hBridge1 : q11EdgeS002G023082P03LogP4 = N3.frac (34975587586399793186806194661125848624033268258904530954159322676035517338186730739801121) (868773527754130987488114786920428939588863340352689626496178632754505517849398020985903966788641) := rfl
  have hBridge2 : q11EdgeS002G023082P03LogP3 = N3.frac (2557547830443658533877546725905812170076914787148943622438198413241) (899870333323759720976024418600209934901969210271841809511819989900298169) := rfl
  have hBridge3 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hInt4 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116942029709 : Int) * (-116942029709 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 982569598067 * 982569598067 := rfl
  have hBridge8 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P03LogY ^ 2) = (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) := pow_two q11EdgeS002G023082P03LogY
  have hBridge10 : (q11EdgeS002G023082P03LogY ^ 2) = N3.frac (13675438312460638624681) (965443015045545930136489) := hBridge9.trans hBridge8
  have hInt11 : (899870333323759720976024418600209934901969210271841809511819989900298169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (868773527754130987488114786920428939588863340352689626496178632754505517849398020985903966788641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2557547830443658533877546725905812170076914787148943622438198413241 : Int) * (13675438312460638624681 : Int) * (868773527754130987488114786920428939588863340352689626496178632754505517849398020985903966788641 : Int) = (34975587586399793186806194661125848624033268258904530954159322676035517338186730739801121 : Int) * 899870333323759720976024418600209934901969210271841809511819989900298169 * 965443015045545930136489 := rfl
  have hBridge15 : (q11EdgeS002G023082P03LogP3 * (q11EdgeS002G023082P03LogY ^ 2)) = N3.frac (34975587586399793186806194661125848624033268258904530954159322676035517338186730739801121) (868773527754130987488114786920428939588863340352689626496178632754505517849398020985903966788641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (868773527754130987488114786920428939588863340352689626496178632754505517849398020985903966788641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (868773527754130987488114786920428939588863340352689626496178632754505517849398020985903966788641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34975587586399793186806194661125848624033268258904530954159322676035517338186730739801121 : Int) * 868773527754130987488114786920428939588863340352689626496178632754505517849398020985903966788641 = (34975587586399793186806194661125848624033268258904530954159322676035517338186730739801121 : Int) * 868773527754130987488114786920428939588863340352689626496178632754505517849398020985903966788641 := rfl
  have hBridge19 : (q11EdgeS002G023082P03LogP3 * (q11EdgeS002G023082P03LogY ^ 2)) = q11EdgeS002G023082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P03LogY ^ 2) 3 q11EdgeS002G023082P03LogP3 q11EdgeS002G023082P03LogP4 q11EdgeS002G023082P03LogP3_exact hBridge19
theorem q11EdgeS002G023082P03LogP5_exact : (q11EdgeS002G023082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P03LogP5 := by
  have hBridge1 : q11EdgeS002G023082P03LogP5 = N3.frac (478306490479874448458935064381483526950209216475630238694871631646229821133422575393275018994293406044902067401) (838751334026703497664973553747139616798233154937542860378508730686606913692428482222276534628594434337037814304144821449) := rfl
  have hBridge2 : q11EdgeS002G023082P03LogP4 = N3.frac (34975587586399793186806194661125848624033268258904530954159322676035517338186730739801121) (868773527754130987488114786920428939588863340352689626496178632754505517849398020985903966788641) := rfl
  have hBridge3 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hInt4 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116942029709 : Int) * (-116942029709 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 982569598067 * 982569598067 := rfl
  have hBridge8 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P03LogY ^ 2) = (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) := pow_two q11EdgeS002G023082P03LogY
  have hBridge10 : (q11EdgeS002G023082P03LogY ^ 2) = N3.frac (13675438312460638624681) (965443015045545930136489) := hBridge9.trans hBridge8
  have hInt11 : (868773527754130987488114786920428939588863340352689626496178632754505517849398020985903966788641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (838751334026703497664973553747139616798233154937542860378508730686606913692428482222276534628594434337037814304144821449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34975587586399793186806194661125848624033268258904530954159322676035517338186730739801121 : Int) * (13675438312460638624681 : Int) * (838751334026703497664973553747139616798233154937542860378508730686606913692428482222276534628594434337037814304144821449 : Int) = (478306490479874448458935064381483526950209216475630238694871631646229821133422575393275018994293406044902067401 : Int) * 868773527754130987488114786920428939588863340352689626496178632754505517849398020985903966788641 * 965443015045545930136489 := rfl
  have hBridge15 : (q11EdgeS002G023082P03LogP4 * (q11EdgeS002G023082P03LogY ^ 2)) = N3.frac (478306490479874448458935064381483526950209216475630238694871631646229821133422575393275018994293406044902067401) (838751334026703497664973553747139616798233154937542860378508730686606913692428482222276534628594434337037814304144821449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (838751334026703497664973553747139616798233154937542860378508730686606913692428482222276534628594434337037814304144821449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (838751334026703497664973553747139616798233154937542860378508730686606913692428482222276534628594434337037814304144821449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (478306490479874448458935064381483526950209216475630238694871631646229821133422575393275018994293406044902067401 : Int) * 838751334026703497664973553747139616798233154937542860378508730686606913692428482222276534628594434337037814304144821449 = (478306490479874448458935064381483526950209216475630238694871631646229821133422575393275018994293406044902067401 : Int) * 838751334026703497664973553747139616798233154937542860378508730686606913692428482222276534628594434337037814304144821449 := rfl
  have hBridge19 : (q11EdgeS002G023082P03LogP4 * (q11EdgeS002G023082P03LogY ^ 2)) = q11EdgeS002G023082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P03LogY ^ 2) 4 q11EdgeS002G023082P03LogP4 q11EdgeS002G023082P03LogP5 q11EdgeS002G023082P03LogP4_exact hBridge19
theorem q11EdgeS002G023082P03LogP6_exact : (q11EdgeS002G023082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P03LogP6 := by
  have hBridge1 : q11EdgeS002G023082P03LogP6 = N3.frac (6541050905007064741355835123810403675814348397183136952436097308441904343094276091964650065638642991841351591171552447170930204124081) (809766616796214424958184714090277801891243897840176006371190036732970418497506265119784237979850038495442153650430249862236761719137075104752561) := rfl
  have hBridge2 : q11EdgeS002G023082P03LogP5 = N3.frac (478306490479874448458935064381483526950209216475630238694871631646229821133422575393275018994293406044902067401) (838751334026703497664973553747139616798233154937542860378508730686606913692428482222276534628594434337037814304144821449) := rfl
  have hBridge3 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hInt4 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-116942029709 : Int) * (-116942029709 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 982569598067 * 982569598067 := rfl
  have hBridge8 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P03LogY ^ 2) = (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) := pow_two q11EdgeS002G023082P03LogY
  have hBridge10 : (q11EdgeS002G023082P03LogY ^ 2) = N3.frac (13675438312460638624681) (965443015045545930136489) := hBridge9.trans hBridge8
  have hInt11 : (838751334026703497664973553747139616798233154937542860378508730686606913692428482222276534628594434337037814304144821449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (809766616796214424958184714090277801891243897840176006371190036732970418497506265119784237979850038495442153650430249862236761719137075104752561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (478306490479874448458935064381483526950209216475630238694871631646229821133422575393275018994293406044902067401 : Int) * (13675438312460638624681 : Int) * (809766616796214424958184714090277801891243897840176006371190036732970418497506265119784237979850038495442153650430249862236761719137075104752561 : Int) = (6541050905007064741355835123810403675814348397183136952436097308441904343094276091964650065638642991841351591171552447170930204124081 : Int) * 838751334026703497664973553747139616798233154937542860378508730686606913692428482222276534628594434337037814304144821449 * 965443015045545930136489 := rfl
  have hBridge15 : (q11EdgeS002G023082P03LogP5 * (q11EdgeS002G023082P03LogY ^ 2)) = N3.frac (6541050905007064741355835123810403675814348397183136952436097308441904343094276091964650065638642991841351591171552447170930204124081) (809766616796214424958184714090277801891243897840176006371190036732970418497506265119784237979850038495442153650430249862236761719137075104752561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (809766616796214424958184714090277801891243897840176006371190036732970418497506265119784237979850038495442153650430249862236761719137075104752561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (809766616796214424958184714090277801891243897840176006371190036732970418497506265119784237979850038495442153650430249862236761719137075104752561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6541050905007064741355835123810403675814348397183136952436097308441904343094276091964650065638642991841351591171552447170930204124081 : Int) * 809766616796214424958184714090277801891243897840176006371190036732970418497506265119784237979850038495442153650430249862236761719137075104752561 = (6541050905007064741355835123810403675814348397183136952436097308441904343094276091964650065638642991841351591171552447170930204124081 : Int) * 809766616796214424958184714090277801891243897840176006371190036732970418497506265119784237979850038495442153650430249862236761719137075104752561 := rfl
  have hBridge19 : (q11EdgeS002G023082P03LogP5 * (q11EdgeS002G023082P03LogY ^ 2)) = q11EdgeS002G023082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P03LogY ^ 2) 5 q11EdgeS002G023082P03LogP5 q11EdgeS002G023082P03LogP6 q11EdgeS002G023082P03LogP5_exact hBridge19
def q11EdgeS002G023082P03LogPositive : QI := ⟨((1261280279981 : Rat) / 1099511627776), ((315320069997 : Rat) / 274877906944)⟩
theorem q11EdgeS002G023082P03LogPositive_exact : logPos q11EdgeS002G023082P03LogArgument q11EdgeS002G023082P03LogK = q11EdgeS002G023082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G023082P03LogArgument q11EdgeS002G023082P03LogK q11EdgeS002G023082P03LogDown q11EdgeS002G023082P03LogUp q11EdgeS002G023082P03LogY q11EdgeS002G023082P03LogH0 q11EdgeS002G023082P03LogP6 q11EdgeS002G023082P03LogPositive
    q11EdgeS002G023082P03LogDown_exact q11EdgeS002G023082P03LogUp_exact q11EdgeS002G023082P03LogY_exact q11EdgeS002G023082P03LogH0_exact q11EdgeS002G023082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P03LogDown = N3.frac (432813784179) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G023082P03LogUp = N3.frac (865627568359) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082P03LogY = N3.frac (-116942029709) (982569598067) := rfl
  have hBridge7 : q11EdgeS002G023082P03LogH0 = N3.frac (2920113583532344176947107199743443084507062591632150314160784316796505656232211103792488220024723489622333715158000121480652) (2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785) := rfl
  have hBridge8 : q11EdgeS002G023082P03LogP6 = N3.frac (6541050905007064741355835123810403675814348397183136952436097308441904343094276091964650065638642991841351591171552447170930204124081) (809766616796214424958184714090277801891243897840176006371190036732970418497506265119784237979850038495442153650430249862236761719137075104752561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (432813784179 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 432813784178 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G023082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (982569598067 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 982569598066 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-116942029709 : Int) * 1 < (0 : Int) * 982569598067 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116942029708 rfl
  have hBridge16 : q11EdgeS002G023082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G023082P03LogY) = N3.frac (116942029709) (982569598067) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-116942029709) (982569598067))
  have hInt18 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2855615859394376173137698517232757676773310201352676167969064491679718324799337095791657904707671714234428264434286030143946317517922595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-116942029709 : Int) * (2920113583532344176947107199743443084507062591632150314160784316796505656232211103792488220024723489622333715158000121480652 : Int) * (2855615859394376173137698517232757676773310201352676167969064491679718324799337095791657904707671714234428264434286030143946317517922595 : Int) = (-341484009439093845902961763074005518366375511210969456838144122977558232158493771902460839997163743037925102507919193835216015252690268 : Int) * 982569598067 * 2906273372402527619409133363733838772205877881858586011211532751829092955944264690900188192488079714977836026563861806320785 := rfl
  have hBridge22 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogH0) = N3.frac (-341484009439093845902961763074005518366375511210969456838144122977558232158493771902460839997163743037925102507919193835216015252690268) (2855615859394376173137698517232757676773310201352676167969064491679718324799337095791657904707671714234428264434286030143946317517922595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2855615859394376173137698517232757676773310201352676167969064491679718324799337095791657904707671714234428264434286030143946317517922595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2855615859394376173137698517232757676773310201352676167969064491679718324799337095791657904707671714234428264434286030143946317517922595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-341484009439093845902961763074005518366375511210969456838144122977558232158493771902460839997163743037925102507919193835216015252690268 : Int) * (2855615859394376173137698517232757676773310201352676167969064491679718324799337095791657904707671714234428264434286030143946317517922595 : Int) = (-682968018878187691805923526148011036732751022421938913676288245955116464316987543804921679994327486075850205015838387670432030505380536 : Int) * 1 * 2855615859394376173137698517232757676773310201352676167969064491679718324799337095791657904707671714234428264434286030143946317517922595 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogH0)) = N3.frac (-682968018878187691805923526148011036732751022421938913676288245955116464316987543804921679994327486075850205015838387670432030505380536) (2855615859394376173137698517232757676773310201352676167969064491679718324799337095791657904707671714234428264434286030143946317517922595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (809766616796214424958184714090277801891243897840176006371190036732970418497506265119784237979850038495442153650430249862236761719137075104752561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (795652059193530818778311087805627571356651769147488147984677425601189709910095512960560740321623128369401074323752107428756357083964167827754715783258899587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (116942029709 : Int) * (6541050905007064741355835123810403675814348397183136952436097308441904343094276091964650065638642991841351591171552447170930204124081 : Int) * (795652059193530818778311087805627571356651769147488147984677425601189709910095512960560740321623128369401074323752107428756357083964167827754715783258899587 : Int) = (764923769261417501838520471989141919940364335031866933405597811367828114190666963734378524153702988810355982389498108392714572931843714624322429 : Int) * 982569598067 * 809766616796214424958184714090277801891243897840176006371190036732970418497506265119784237979850038495442153650430249862236761719137075104752561 := rfl
  have hBridge32 : ((-q11EdgeS002G023082P03LogY) * q11EdgeS002G023082P03LogP6) = N3.frac (764923769261417501838520471989141919940364335031866933405597811367828114190666963734378524153702988810355982389498108392714572931843714624322429) (795652059193530818778311087805627571356651769147488147984677425601189709910095512960560740321623128369401074323752107428756357083964167827754715783258899587) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (982569598067 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-116942029709 : Int) * (-116942029709 : Int) * (965443015045545930136489 : Int) = (13675438312460638624681 : Int) * 982569598067 * 982569598067 := rfl
  have hBridge37 : (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) = N3.frac (13675438312460638624681) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G023082P03LogY ^ 2) = (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogY) := pow_two q11EdgeS002G023082P03LogY
  have hBridge39 : (q11EdgeS002G023082P03LogY ^ 2) = N3.frac (13675438312460638624681) (965443015045545930136489) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 965443015045545930136489 - (13675438312460638624681 : Int) * 1) * (965443015045545930136489 : Int) = (951767576733085291511808 : Int) * 1 * 965443015045545930136489 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G023082P03LogY ^ 2)) = N3.frac (951767576733085291511808) (965443015045545930136489) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (795652059193530818778311087805627571356651769147488147984677425601189709910095512960560740321623128369401074323752107428756357083964167827754715783258899587 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (965443015045545930136489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (784381698867634119211916887266507642948060268616224475765303002595080717002525281489083368784785346848103065639580420597718471471010749604818839869339992064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (951767576733085291511808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (764923769261417501838520471989141919940364335031866933405597811367828114190666963734378524153702988810355982389498108392714572931843714624322429 : Int) * 965443015045545930136489 * (784381698867634119211916887266507642948060268616224475765303002595080717002525281489083368784785346848103065639580420597718471471010749604818839869339992064 : Int) = (764923769261417501838520471989141919940364335031866933405597811367828114190666963734378524153702988810355982389498108392714572931843714624322429 : Int) * 795652059193530818778311087805627571356651769147488147984677425601189709910095512960560740321623128369401074323752107428756357083964167827754715783258899587 * (951767576733085291511808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G023082P03LogY) * q11EdgeS002G023082P03LogP6) / ((1 : Rat) - (q11EdgeS002G023082P03LogY ^ 2))) = N3.frac (764923769261417501838520471989141919940364335031866933405597811367828114190666963734378524153702988810355982389498108392714572931843714624322429) (784381698867634119211916887266507642948060268616224475765303002595080717002525281489083368784785346848103065639580420597718471471010749604818839869339992064) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (784381698867634119211916887266507642948060268616224475765303002595080717002525281489083368784785346848103065639580420597718471471010749604818839869339992064 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (392190849433817059605958443633253821474030134308112237882651501297540358501262640744541684392392673424051532819790210298859235735505374802409419934669996032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (764923769261417501838520471989141919940364335031866933405597811367828114190666963734378524153702988810355982389498108392714572931843714624322429 : Int) * (392190849433817059605958443633253821474030134308112237882651501297540358501262640744541684392392673424051532819790210298859235735505374802409419934669996032 : Int) = (764923769261417501838520471989141919940364335031866933405597811367828114190666963734378524153702988810355982389498108392714572931843714624322429 : Int) * 1 * 784381698867634119211916887266507642948060268616224475765303002595080717002525281489083368784785346848103065639580420597718471471010749604818839869339992064 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G023082P03LogY) * q11EdgeS002G023082P03LogP6) / ((1 : Rat) - (q11EdgeS002G023082P03LogY ^ 2)))) = N3.frac (764923769261417501838520471989141919940364335031866933405597811367828114190666963734378524153702988810355982389498108392714572931843714624322429) (392190849433817059605958443633253821474030134308112237882651501297540358501262640744541684392392673424051532819790210298859235735505374802409419934669996032) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G023082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G023082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G023082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G023082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((865627568359 : Int) * 549755813888 - (432813784179 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS002G023082P03LogUp - q11EdgeS002G023082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (865627568358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (432813784179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (865627568358 : Int) = (1 : Int) * 1099511627776 * (432813784179 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G023082P03LogUp - q11EdgeS002G023082P03LogDown) / q11EdgeS002G023082P03LogDown) = N3.frac (1) (865627568358) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2855615859394376173137698517232757676773310201352676167969064491679718324799337095791657904707671714234428264434286030143946317517922595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (392190849433817059605958443633253821474030134308112237882651501297540358501262640744541684392392673424051532819790210298859235735505374802409419934669996032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-682968018878187691805923526148011036732751022421938913676288245955116464316987543804921679994327486075850205015838387670432030505380536 : Int) * 392190849433817059605958443633253821474030134308112237882651501297540358501262640744541684392392673424051532819790210298859235735505374802409419934669996032 - (764923769261417501838520471989141919940364335031866933405597811367828114190666963734378524153702988810355982389498108392714572931843714624322429 : Int) * 2855615859394376173137698517232757676773310201352676167969064491679718324799337095791657904707671714234428264434286030143946317517922595) * (64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280 : Int) = (-15476828959980706419921398419456601866214977188867592360056557118543503690242110471172657701416262527988825289362694485922592576217173580769158497870007900049 : Int) * 2855615859394376173137698517232757676773310201352676167969064491679718324799337095791657904707671714234428264434286030143946317517922595 * 392190849433817059605958443633253821474030134308112237882651501297540358501262640744541684392392673424051532819790210298859235735505374802409419934669996032 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P03LogY) * q11EdgeS002G023082P03LogP6) / ((1 : Rat) - (q11EdgeS002G023082P03LogY ^ 2))))) = N3.frac (-15476828959980706419921398419456601866214977188867592360056557118543503690242110471172657701416262527988825289362694485922592576217173580769158497870007900049) (64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G023082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6171368613870603068826975173901260427781579223712779927314519664201179423590501377377450745081404792305803576971567602091958417545164760818248204156928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-15476828959980706419921398419456601866214977188867592360056557118543503690242110471172657701416262527988825289362694485922592576217173580769158497870007900049 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280) * (6171368613870603068826975173901260427781579223712779927314519664201179423590501377377450745081404792305803576971567602091958417545164760818248204156928000000000000000000000 : Int) = (7079348081946487286833050926735574851462314257437239551634708773704411594022941814772737621778294028471422642037716655364866275229551326774583922486191630803839554080491327 : Int) * 64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P03LogY) * q11EdgeS002G023082P03LogP6) / ((1 : Rat) - (q11EdgeS002G023082P03LogY ^ 2))))) + ((q11EdgeS002G023082P03LogK : Rat) * L2.lo)) = N3.frac (7079348081946487286833050926735574851462314257437239551634708773704411594022941814772737621778294028471422642037716655364866275229551326774583922486191630803839554080491327) (6171368613870603068826975173901260427781579223712779927314519664201179423590501377377450745081404792305803576971567602091958417545164760818248204156928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2855615859394376173137698517232757676773310201352676167969064491679718324799337095791657904707671714234428264434286030143946317517922595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (392190849433817059605958443633253821474030134308112237882651501297540358501262640744541684392392673424051532819790210298859235735505374802409419934669996032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-682968018878187691805923526148011036732751022421938913676288245955116464316987543804921679994327486075850205015838387670432030505380536 : Int) * 392190849433817059605958443633253821474030134308112237882651501297540358501262640744541684392392673424051532819790210298859235735505374802409419934669996032 + (764923769261417501838520471989141919940364335031866933405597811367828114190666963734378524153702988810355982389498108392714572931843714624322429 : Int) * 2855615859394376173137698517232757676773310201352676167969064491679718324799337095791657904707671714234428264434286030143946317517922595) * (64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280 : Int) = (-15476828959728281576065130643849890110458560355287272129496041030519656412490727193489737603383917615018103303055277011734058200447577771701650072043981498479 : Int) * 2855615859394376173137698517232757676773310201352676167969064491679718324799337095791657904707671714234428264434286030143946317517922595 * 392190849433817059605958443633253821474030134308112237882651501297540358501262640744541684392392673424051532819790210298859235735505374802409419934669996032 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P03LogY) * q11EdgeS002G023082P03LogP6) / ((1 : Rat) - (q11EdgeS002G023082P03LogY ^ 2))))) = N3.frac (-15476828959728281576065130643849890110458560355287272129496041030519656412490727193489737603383917615018103303055277011734058200447577771701650072043981498479) (64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (865627568358 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-15476828959728281576065130643849890110458560355287272129496041030519656412490727193489737603383917615018103303055277011734058200447577771701650072043981498479 : Int) * 865627568358 + (1 : Int) * 64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280) * (64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280 : Int) = (-15476828959653524841734995603667349622313966760519215406476015618841145267460758405305325817699164609728415931151635856241466667095483785531019309746781022319 : Int) * 64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280 * 865627568358 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P03LogY) * q11EdgeS002G023082P03LogP6) / ((1 : Rat) - (q11EdgeS002G023082P03LogY ^ 2))))) + ((q11EdgeS002G023082P03LogUp - q11EdgeS002G023082P03LogDown) / q11EdgeS002G023082P03LogDown)) = N3.frac (-15476828959653524841734995603667349622313966760519215406476015618841145267460758405305325817699164609728415931151635856241466667095483785531019309746781022319) (64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G023082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6171368613870603068826975173901260427781579223712779927314519664201179423590501377377450745081404792305803576971567602091958417545164760818248204156928000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-15476828959653524841734995603667349622313966760519215406476015618841145267460758405305325817699164609728415931151635856241466667095483785531019309746781022319 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280) * (6171368613870603068826975173901260427781579223712779927314519664201179423590501377377450745081404792305803576971567602091958417545164760818248204156928000000000000000000000 : Int) = (7079348081977689753637157238161967585376782709389921161233533412454872739546263639923753876396224878472386626914401627356506644163440769660627731987452736476179480664586433 : Int) * 64711490156579814834983143199486880543214972160838519250637497714094159152708335722849377924744791114968502915265384699311773896358386842397554289220549345280 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P03LogY) * q11EdgeS002G023082P03LogP6) / ((1 : Rat) - (q11EdgeS002G023082P03LogY ^ 2))))) + ((q11EdgeS002G023082P03LogUp - q11EdgeS002G023082P03LogDown) / q11EdgeS002G023082P03LogDown)) + ((q11EdgeS002G023082P03LogK : Rat) * L2.hi)) = N3.frac (7079348081977689753637157238161967585376782709389921161233533412454872739546263639923753876396224878472386626914401627356506644163440769660627731987452736476179480664586433) (6171368613870603068826975173901260427781579223712779927314519664201179423590501377377450745081404792305803576971567602091958417545164760818248204156928000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6171368613870603068826975173901260427781579223712779927314519664201179423590501377377450745081404792305803576971567602091958417545164760818248204156928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1261280279981 : Int) * 6171368613870603068826975173901260427781579223712779927314519664201179423590501377377450745081404792305803576971567602091958417545164760818248204156928000000000000000000000 ≤ (7079348081946487286833050926735574851462314257437239551634708773704411594022941814772737621778294028471422642037716655364866275229551326774583922486191630803839554080491327 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5215556515692575827819306457272489116084272526832854005252731119807853498111010756895799952695308111462336083476407288234895122448266844910972967339283457775001875620298752 rfl
  have hInt115 : (7079348081946487286833050926735574851462314257437239551634708773704411594022941814772737621778294028471422642037716655364866275229551326774583922486191630803839554080491327 : Int) * 1099511627776 < ((1261280279981 : Int)+1) * 6171368613870603068826975173901260427781579223712779927314519664201179423590501377377450745081404792305803576971567602091958417545164760818248204156928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 955812098178027241007668716628771311697306696879925922061788544393325925479490620481650792386096680843467493495160313857063295096897915907275236817644542224998124379701247 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P03LogY) * q11EdgeS002G023082P03LogP6) / ((1 : Rat) - (q11EdgeS002G023082P03LogY ^ 2))))) + ((q11EdgeS002G023082P03LogK : Rat) * L2.lo))) = N3.frac (1261280279981) 1099511627776 := root129_rdn_cert (1261280279981 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6171368613870603068826975173901260427781579223712779927314519664201179423590501377377450745081404792305803576971567602091958417545164760818248204156928000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1261280279988 : Int)-1) * 6171368613870603068826975173901260427781579223712779927314519664201179423590501377377450745081404792305803576971567602091958417545164760818248204156928000000000000000000000 < (7079348081977689753637157238161967585376782709389921161233533412454872739546263639923753876396224878472386626914401627356506644163440769660627731987452736476179480664586433 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2494819898878492412245718688020974513686599482819599330260313919589972299069141628227121323774081538542854806932472386577107695633090537581136764989735035049747225675563007 rfl
  have hInt119 : (7079348081977689753637157238161967585376782709389921161233533412454872739546263639923753876396224878472386626914401627356506644163440769660627731987452736476179480664586433 : Int) * 1099511627776 ≤ (1261280279988 : Int) * 6171368613870603068826975173901260427781579223712779927314519664201179423590501377377450745081404792305803576971567602091958417545164760818248204156928000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3676548714992110656581256485880285914094979740893180597054205744611207124521359749150329421307323253762948770039095215514850721912074223237111439167192964950252774324436992 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P03LogY) * q11EdgeS002G023082P03LogP6) / ((1 : Rat) - (q11EdgeS002G023082P03LogY ^ 2))))) + ((q11EdgeS002G023082P03LogUp - q11EdgeS002G023082P03LogDown) / q11EdgeS002G023082P03LogDown)) + ((q11EdgeS002G023082P03LogK : Rat) * L2.hi))) = N3.frac (1261280279988) 1099511627776 := root129_rup_cert (1261280279988 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G023082P03LogPositive.lo = N3.frac (1261280279981) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G023082P03LogPositive.hi = N3.frac (315320069997) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1261280279981 : Int) * 1099511627776 = (1261280279981 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G023082P03LogY) * q11EdgeS002G023082P03LogP6) / ((1 : Rat) - (q11EdgeS002G023082P03LogY ^ 2))))) + ((q11EdgeS002G023082P03LogK : Rat) * L2.lo))) = q11EdgeS002G023082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1261280279988 : Int) * 274877906944 = (315320069997 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G023082P03LogY * q11EdgeS002G023082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G023082P03LogY) * q11EdgeS002G023082P03LogP6) / ((1 : Rat) - (q11EdgeS002G023082P03LogY ^ 2))))) + ((q11EdgeS002G023082P03LogUp - q11EdgeS002G023082P03LogDown) / q11EdgeS002G023082P03LogDown)) + ((q11EdgeS002G023082P03LogK : Rat) * L2.hi))) = q11EdgeS002G023082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G023082P03LogValue : QI := ⟨((1261280279981 : Rat) / 1099511627776), ((315320069997 : Rat) / 274877906944)⟩
theorem q11EdgeS002G023082P03LogValue_exact : logI q11EdgeS002G023082P03LogArgument = q11EdgeS002G023082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G023082P03LogArgument q11EdgeS002G023082P03LogK q11EdgeS002G023082P03LogPositive q11EdgeS002G023082P03LogValue q11EdgeS002G023082P03LogK_exact q11EdgeS002G023082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P03LogArgument = N3.frac (4982997294869120089944961505676421440915441) (1582338544645122037217132080825943251562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1582338544645122037217132080825943251562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1582338544645122037217132080825943251562499 rfl
  have hInt7 : (0 : Int) * 1582338544645122037217132080825943251562500 < (4982997294869120089944961505676421440915441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4982997294869120089944961505676421440915440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G023082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P03LogPositive.lo = N3.frac (1261280279981) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G023082P03LogPositive.hi = N3.frac (315320069997) (274877906944) := rfl
  have hBridge11 : q11EdgeS002G023082P03LogValue.lo = N3.frac (1261280279981) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G023082P03LogValue.hi = N3.frac (315320069997) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1261280279981 : Int) * 1099511627776 = (1261280279981 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G023082P03LogPositive.lo = q11EdgeS002G023082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (315320069997 : Int) * 274877906944 = (315320069997 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS002G023082P03LogPositive.hi = q11EdgeS002G023082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G023082P03AtanMagnitude : Rat := ((740205955699016383757 : Rat) / 75904606212500000000)
def q11EdgeS002G023082P03AtanReduced : Rat := ((75904606212500000000 : Rat) / 740205955699016383757)
def q11EdgeS002G023082P03AtanRatio : Rat := ((75904606212500000000 : Rat) / 740205955699016383757)
def q11EdgeS002G023082P03AtanDown : Rat := ((56374848439 : Rat) / 549755813888)
def q11EdgeS002G023082P03AtanUp : Rat := ((112749696879 : Rat) / 1099511627776)
def q11EdgeS002G023082P03AtanIndex : Nat := 0
theorem q11EdgeS002G023082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G023082P03AtanArgument = q11EdgeS002G023082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G023082P03AtanArgument = N3.frac (740205955699016383757) (75904606212500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75904606212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75904606212499999999 rfl
  have hInt5 : (0 : Int) * 75904606212500000000 ≤ (740205955699016383757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740205955699016383757 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G023082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G023082P03AtanMagnitude = N3.frac (740205955699016383757) (75904606212500000000) := rfl
  have hInt8 : (75904606212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (75904606212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (740205955699016383757 : Int) * 75904606212500000000 = (740205955699016383757 : Int) * 75904606212500000000 := rfl
  have hBridge11 : q11EdgeS002G023082P03AtanArgument = q11EdgeS002G023082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G023082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G023082P03AtanMagnitude = q11EdgeS002G023082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G023082P03AtanMagnitude = N3.frac (740205955699016383757) (75904606212500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (75904606212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75904606212499999999 rfl
  have hInt5 : (1 : Int) * 75904606212500000000 < (740205955699016383757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 664301349486516383756 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G023082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (75904606212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (740205955699016383757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (740205955699016383757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 75904606212500000000 * (740205955699016383757 : Int) = (75904606212500000000 : Int) * 1 * (740205955699016383757 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G023082P03AtanMagnitude) = N3.frac (75904606212500000000) (740205955699016383757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G023082P03AtanReduced = N3.frac (75904606212500000000) (740205955699016383757) := rfl
  have hInt14 : (740205955699016383757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (740205955699016383757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (75904606212500000000 : Int) * 740205955699016383757 = (75904606212500000000 : Int) * 740205955699016383757 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G023082P03AtanMagnitude) = q11EdgeS002G023082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G023082P03AtanIndex_exact : atIdx q11EdgeS002G023082P03AtanReduced = q11EdgeS002G023082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G023082P03AtanReduced = N3.frac (75904606212500000000) (740205955699016383757) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (740205955699016383757 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740205955699016383756 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (75904606212500000000 : Int) * 8 < (1 : Int) * 740205955699016383757 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 132969105999016383756 rfl
  have hBridge13 : q11EdgeS002G023082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G023082P03AtanIndex]
theorem q11EdgeS002G023082P03AtanRatio_exact : (q11EdgeS002G023082P03AtanReduced - (q11EdgeS002G023082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G023082P03AtanReduced * ((q11EdgeS002G023082P03AtanIndex : Rat) / 4)) = q11EdgeS002G023082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G023082P03AtanReduced = N3.frac (75904606212500000000) (740205955699016383757) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G023082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G023082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G023082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G023082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (740205955699016383757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (740205955699016383757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((75904606212500000000 : Int) * 1 - (0 : Int) * 740205955699016383757) * (740205955699016383757 : Int) = (75904606212500000000 : Int) * 740205955699016383757 * 1 := rfl
  have hBridge16 : (q11EdgeS002G023082P03AtanReduced - ((q11EdgeS002G023082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (75904606212500000000) (740205955699016383757) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (740205955699016383757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75904606212500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 740205955699016383757 * 1 := rfl
  have hBridge22 : (q11EdgeS002G023082P03AtanReduced * ((q11EdgeS002G023082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G023082P03AtanReduced * ((q11EdgeS002G023082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (740205955699016383757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (740205955699016383757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (75904606212500000000 : Int) * 1 * (740205955699016383757 : Int) = (75904606212500000000 : Int) * 740205955699016383757 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P03AtanReduced - ((q11EdgeS002G023082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P03AtanReduced * ((q11EdgeS002G023082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (75904606212500000000) (740205955699016383757) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G023082P03AtanRatio = N3.frac (75904606212500000000) (740205955699016383757) := rfl
  have hInt35 : (740205955699016383757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (740205955699016383757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (75904606212500000000 : Int) * 740205955699016383757 = (75904606212500000000 : Int) * 740205955699016383757 := rfl
  have hBridge38 : ((q11EdgeS002G023082P03AtanReduced - ((q11EdgeS002G023082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G023082P03AtanReduced * ((q11EdgeS002G023082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G023082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G023082P03AtanDown_exact : rdn q11EdgeS002G023082P03AtanRatio = q11EdgeS002G023082P03AtanDown := by
  have hBridge1 : q11EdgeS002G023082P03AtanRatio = N3.frac (75904606212500000000) (740205955699016383757) := rfl
  have hInt2 : 0 < (740205955699016383757 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (112749696878 : Int) * 740205955699016383757 ≤ (75904606212500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47763287042527189354 rfl
  have hInt4 : (75904606212500000000 : Int) * 1099511627776 < ((112749696878 : Int)+1) * 740205955699016383757 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 692442668656489194402 rfl
  have hBridge5 : (rdn q11EdgeS002G023082P03AtanRatio) = N3.frac (112749696878) 1099511627776 := root129_rdn_cert (112749696878 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112749696878 : Int) * 549755813888 = (56374848439 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G023082P03AtanRatio) = q11EdgeS002G023082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G023082P03AtanUp_exact : rup q11EdgeS002G023082P03AtanRatio = q11EdgeS002G023082P03AtanUp := by
  have hBridge1 : q11EdgeS002G023082P03AtanRatio = N3.frac (75904606212500000000) (740205955699016383757) := rfl
  have hInt2 : 0 < (740205955699016383757 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((112749696879 : Int)-1) * 740205955699016383757 < (75904606212500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47763287042527189353 rfl
  have hInt4 : (75904606212500000000 : Int) * 1099511627776 ≤ (112749696879 : Int) * 740205955699016383757 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 692442668656489194403 rfl
  have hBridge5 : (rup q11EdgeS002G023082P03AtanRatio) = N3.frac (112749696879) 1099511627776 := root129_rup_cert (112749696879 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G023082P03AtanUp = N3.frac (112749696879) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (112749696879 : Int) * 1099511627776 = (112749696879 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G023082P03AtanRatio) = q11EdgeS002G023082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G023082P03AtanH0 : Rat := ((1243907600435694409990650383497937854029662844183146396890956893844136951176484864808913100695010317772092142641907211011 : Rat) / (495 * 2 ^ 390))
def q11EdgeS002G023082P03AtanH1 : Rat := ((1368089004760129369745617307556888144566172431509455513622951987412300202618784995809959086407789 : Rat) / (495 * 2 ^ 312))
def q11EdgeS002G023082P03AtanH2 : Rat := ((2712729504281449887858272829993074968498755241681151467920265531221245731 : Rat) / (495 * 2 ^ 234))
def q11EdgeS002G023082P03AtanH3 : Rat := ((8969716985221838140031230160857124096515443754399 : Rat) / (693 * 2 ^ 156))
def q11EdgeS002G023082P03AtanH4 : Rat := ((3295942892111548243811495 : Rat) / (99 * 2 ^ 78))
def q11EdgeS002G023082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G023082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G023082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G023082P03AtanP1 : Rat := ((3178123536520220736721 : Rat) / (1 * 2 ^ 78))
def q11EdgeS002G023082P03AtanP2 : Rat := ((10100469213383794830847168745826539997831841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS002G023082P03AtanP3 : Rat := ((32100538936952918088324822910300954242065651084056230067691733361 : Rat) / (1 * 2 ^ 234))
def q11EdgeS002G023082P03AtanP4 : Rat := ((102019478330513855115308039723058585843116508683039722301358235290034949724980913449281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS002G023082P03AtanP5 : Rat := ((324230505265720718093046487776458816404468850174467396542579010156005694725061010839706655509864499087747601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS002G023082P03AtanP6 : Rat := ((1030444600042830380491087382577897869248116274948781004771072576729560031064455671238165507812449607890489843563948825416720356321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS002G023082P03AtanH6_exact : hsum (-q11EdgeS002G023082P03AtanDown ^ 2) 6 0 = q11EdgeS002G023082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56374848439 : Int) * (56374848439 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3178123536520220736721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03AtanDown ^ 2) = (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) := pow_two q11EdgeS002G023082P03AtanDown
  have hBridge8 : (q11EdgeS002G023082P03AtanDown ^ 2) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P03AtanDown ^ 2)) = N3.frac (-3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G023082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G023082P03AtanH5_exact : hsum (-q11EdgeS002G023082P03AtanDown ^ 2) 5 1 = q11EdgeS002G023082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56374848439 : Int) * (56374848439 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3178123536520220736721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03AtanDown ^ 2) = (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) := pow_two q11EdgeS002G023082P03AtanDown
  have hBridge8 : (q11EdgeS002G023082P03AtanDown ^ 2) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P03AtanDown ^ 2)) = N3.frac (-3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3178123536520220736721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH6)) = q11EdgeS002G023082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P03AtanDown ^ 2) 5 0 q11EdgeS002G023082P03AtanH6 q11EdgeS002G023082P03AtanH5 q11EdgeS002G023082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_04763c4cf91d9be1 : q11EdgeS002G023082P03AtanH4 = N3.frac (3295942892111548243811495) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P03AtanH4_exact : hsum (-q11EdgeS002G023082P03AtanDown ^ 2) 4 2 = q11EdgeS002G023082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56374848439 : Int) * (56374848439 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3178123536520220736721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03AtanDown ^ 2) = (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) := pow_two q11EdgeS002G023082P03AtanDown
  have hBridge8 : (q11EdgeS002G023082P03AtanDown ^ 2) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P03AtanDown ^ 2)) = N3.frac (-3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P03AtanH4 = N3.frac (3295942892111548243811495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_04763c4cf91d9be1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3178123536520220736721 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-3178123536520220736721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH5) = N3.frac (-3178123536520220736721) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-3178123536520220736721 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3295942892111548243811495 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH5)) = N3.frac (3295942892111548243811495) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3295942892111548243811495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3295942892111548243811495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH5)) = q11EdgeS002G023082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P03AtanDown ^ 2) 4 1 q11EdgeS002G023082P03AtanH5 q11EdgeS002G023082P03AtanH4 q11EdgeS002G023082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_423e5cc3446d92db : q11EdgeS002G023082P03AtanH3 = N3.frac (8969716985221838140031230160857124096515443754399) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P03AtanH3_exact : hsum (-q11EdgeS002G023082P03AtanDown ^ 2) 3 3 = q11EdgeS002G023082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56374848439 : Int) * (56374848439 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3178123536520220736721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03AtanDown ^ 2) = (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) := pow_two q11EdgeS002G023082P03AtanDown
  have hBridge8 : (q11EdgeS002G023082P03AtanDown ^ 2) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P03AtanDown ^ 2)) = N3.frac (-3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P03AtanH3 = N3.frac (8969716985221838140031230160857124096515443754399) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_423e5cc3446d92db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P03AtanH4 = N3.frac (3295942892111548243811495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_04763c4cf91d9be1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3178123536520220736721 : Int) * (3295942892111548243811495 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-10474913680446238050581391653553869657948407895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH4) = N3.frac (-10474913680446238050581391653553869657948407895) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-10474913680446238050581391653553869657948407895 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8969716985221838140031230160857124096515443754399 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH4)) = N3.frac (8969716985221838140031230160857124096515443754399) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8969716985221838140031230160857124096515443754399 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8969716985221838140031230160857124096515443754399 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH4)) = q11EdgeS002G023082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P03AtanDown ^ 2) 3 2 q11EdgeS002G023082P03AtanH4 q11EdgeS002G023082P03AtanH3 q11EdgeS002G023082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec6dc4d4c925345c : q11EdgeS002G023082P03AtanH2 = N3.frac (2712729504281449887858272829993074968498755241681151467920265531221245731) (((495 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P03AtanH2_exact : hsum (-q11EdgeS002G023082P03AtanDown ^ 2) 2 4 = q11EdgeS002G023082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56374848439 : Int) * (56374848439 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3178123536520220736721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03AtanDown ^ 2) = (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) := pow_two q11EdgeS002G023082P03AtanDown
  have hBridge8 : (q11EdgeS002G023082P03AtanDown ^ 2) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P03AtanDown ^ 2)) = N3.frac (-3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P03AtanH2 = N3.frac (2712729504281449887858272829993074968498755241681151467920265531221245731) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec6dc4d4c925345c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P03AtanH3 = N3.frac (8969716985221838140031230160857124096515443754399) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_423e5cc3446d92db
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3178123536520220736721 : Int) * (8969716985221838140031230160857124096515443754399 : Int) * (((99 * 2 ^ 234 : Nat) : Int) : Int) = (-4072409809522674393178098293725422134376782259664321584818812280655097 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH3) = N3.frac (-4072409809522674393178098293725422134376782259664321584818812280655097) (((99 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 234 : Nat) : Int) + (-4072409809522674393178098293725422134376782259664321584818812280655097 : Int) * 5) * (((495 * 2 ^ 234 : Nat) : Int) : Int) = (2712729504281449887858272829993074968498755241681151467920265531221245731 : Int) * 5 * ((99 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH3)) = N3.frac (2712729504281449887858272829993074968498755241681151467920265531221245731) (((495 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (2712729504281449887858272829993074968498755241681151467920265531221245731 : Int) * ((495 * 2 ^ 234 : Nat) : Int) = (2712729504281449887858272829993074968498755241681151467920265531221245731 : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH3)) = q11EdgeS002G023082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P03AtanDown ^ 2) 2 3 q11EdgeS002G023082P03AtanH3 q11EdgeS002G023082P03AtanH2 q11EdgeS002G023082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1fe528f71a055f1d : q11EdgeS002G023082P03AtanH1 = N3.frac (1368089004760129369745617307556888144566172431509455513622951987412300202618784995809959086407789) (((495 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P03AtanH1_exact : hsum (-q11EdgeS002G023082P03AtanDown ^ 2) 1 5 = q11EdgeS002G023082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56374848439 : Int) * (56374848439 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3178123536520220736721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03AtanDown ^ 2) = (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) := pow_two q11EdgeS002G023082P03AtanDown
  have hBridge8 : (q11EdgeS002G023082P03AtanDown ^ 2) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P03AtanDown ^ 2)) = N3.frac (-3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P03AtanH1 = N3.frac (1368089004760129369745617307556888144566172431509455513622951987412300202618784995809959086407789) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1fe528f71a055f1d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P03AtanH2 = N3.frac (2712729504281449887858272829993074968498755241681151467920265531221245731) (((495 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ec6dc4d4c925345c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3178123536520220736721 : Int) * (2712729504281449887858272829993074968498755241681151467920265531221245731 : Int) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (-8621389485769706798049026497705991798851967665730842006977173879364855013268483697028196188051 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH2) = N3.frac (-8621389485769706798049026497705991798851967665730842006977173879364855013268483697028196188051) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 312 : Nat) : Int) + (-8621389485769706798049026497705991798851967665730842006977173879364855013268483697028196188051 : Int) * 3) * (((495 * 2 ^ 312 : Nat) : Int) : Int) = (1368089004760129369745617307556888144566172431509455513622951987412300202618784995809959086407789 : Int) * 3 * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH2)) = N3.frac (1368089004760129369745617307556888144566172431509455513622951987412300202618784995809959086407789) (((495 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1368089004760129369745617307556888144566172431509455513622951987412300202618784995809959086407789 : Int) * ((495 * 2 ^ 312 : Nat) : Int) = (1368089004760129369745617307556888144566172431509455513622951987412300202618784995809959086407789 : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH2)) = q11EdgeS002G023082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P03AtanDown ^ 2) 1 4 q11EdgeS002G023082P03AtanH2 q11EdgeS002G023082P03AtanH1 q11EdgeS002G023082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a931b9a254a8b874 : q11EdgeS002G023082P03AtanH0 = N3.frac (1243907600435694409990650383497937854029662844183146396890956893844136951176484864808913100695010317772092142641907211011) (((495 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P03AtanH0_exact : hsum (-q11EdgeS002G023082P03AtanDown ^ 2) 0 6 = q11EdgeS002G023082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (56374848439 : Int) * (56374848439 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3178123536520220736721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G023082P03AtanDown ^ 2) = (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) := pow_two q11EdgeS002G023082P03AtanDown
  have hBridge8 : (q11EdgeS002G023082P03AtanDown ^ 2) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G023082P03AtanDown ^ 2)) = N3.frac (-3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G023082P03AtanH0 = N3.frac (1243907600435694409990650383497937854029662844183146396890956893844136951176484864808913100695010317772092142641907211011) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a931b9a254a8b874
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G023082P03AtanH1 = N3.frac (1368089004760129369745617307556888144566172431509455513622951987412300202618784995809959086407789) (((495 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1fe528f71a055f1d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-3178123536520220736721 : Int) * (1368089004760129369745617307556888144566172431509455513622951987412300202618784995809959086407789 : Int) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (-4347955866082691454349606874611831315263295905198953549645041202367514544546767360690854259743809728661832091012719869 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((495 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH1) = N3.frac (-4347955866082691454349606874611831315263295905198953549645041202367514544546767360690854259743809728661832091012719869) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 390 : Nat) : Int) + (-4347955866082691454349606874611831315263295905198953549645041202367514544546767360690854259743809728661832091012719869 : Int) * 1) * (((495 * 2 ^ 390 : Nat) : Int) : Int) = (1243907600435694409990650383497937854029662844183146396890956893844136951176484864808913100695010317772092142641907211011 : Int) * 1 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH1)) = N3.frac (1243907600435694409990650383497937854029662844183146396890956893844136951176484864808913100695010317772092142641907211011) (((495 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1243907600435694409990650383497937854029662844183146396890956893844136951176484864808913100695010317772092142641907211011 : Int) * ((495 * 2 ^ 390 : Nat) : Int) = (1243907600435694409990650383497937854029662844183146396890956893844136951176484864808913100695010317772092142641907211011 : Int) * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G023082P03AtanDown ^ 2)) * q11EdgeS002G023082P03AtanH1)) = q11EdgeS002G023082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G023082P03AtanDown ^ 2) 0 5 q11EdgeS002G023082P03AtanH1 q11EdgeS002G023082P03AtanH0 q11EdgeS002G023082P03AtanH1_exact hBridge33
theorem q11EdgeS002G023082P03AtanP0_exact : (q11EdgeS002G023082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G023082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G023082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G023082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d57bd959da213e9d : q11EdgeS002G023082P03AtanP1 = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P03AtanP1_exact : (q11EdgeS002G023082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G023082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G023082P03AtanP1 = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d57bd959da213e9d
  have hBridge2 : q11EdgeS002G023082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56374848439 : Int) * (56374848439 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3178123536520220736721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P03AtanDown ^ 2) = (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) := pow_two q11EdgeS002G023082P03AtanDown
  have hBridge10 : (q11EdgeS002G023082P03AtanDown ^ 2) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3178123536520220736721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3178123536520220736721 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P03AtanP0 * (q11EdgeS002G023082P03AtanDown ^ 2)) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3178123536520220736721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (3178123536520220736721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P03AtanP0 * (q11EdgeS002G023082P03AtanDown ^ 2)) = q11EdgeS002G023082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P03AtanDown ^ 2) 0 q11EdgeS002G023082P03AtanP0 q11EdgeS002G023082P03AtanP1 q11EdgeS002G023082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3332a2584cfa8e39 : q11EdgeS002G023082P03AtanP2 = N3.frac (10100469213383794830847168745826539997831841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P03AtanP2_exact : (q11EdgeS002G023082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G023082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G023082P03AtanP2 = N3.frac (10100469213383794830847168745826539997831841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3332a2584cfa8e39
  have hBridge2 : q11EdgeS002G023082P03AtanP1 = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d57bd959da213e9d
  have hBridge3 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56374848439 : Int) * (56374848439 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3178123536520220736721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P03AtanDown ^ 2) = (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) := pow_two q11EdgeS002G023082P03AtanDown
  have hBridge10 : (q11EdgeS002G023082P03AtanDown ^ 2) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3178123536520220736721 : Int) * (3178123536520220736721 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (10100469213383794830847168745826539997831841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P03AtanP1 * (q11EdgeS002G023082P03AtanDown ^ 2)) = N3.frac (10100469213383794830847168745826539997831841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10100469213383794830847168745826539997831841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (10100469213383794830847168745826539997831841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P03AtanP1 * (q11EdgeS002G023082P03AtanDown ^ 2)) = q11EdgeS002G023082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P03AtanDown ^ 2) 1 q11EdgeS002G023082P03AtanP1 q11EdgeS002G023082P03AtanP2 q11EdgeS002G023082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a2d551b20628f07c : q11EdgeS002G023082P03AtanP3 = N3.frac (32100538936952918088324822910300954242065651084056230067691733361) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P03AtanP3_exact : (q11EdgeS002G023082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G023082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G023082P03AtanP3 = N3.frac (32100538936952918088324822910300954242065651084056230067691733361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a2d551b20628f07c
  have hBridge2 : q11EdgeS002G023082P03AtanP2 = N3.frac (10100469213383794830847168745826539997831841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3332a2584cfa8e39
  have hBridge3 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56374848439 : Int) * (56374848439 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3178123536520220736721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P03AtanDown ^ 2) = (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) := pow_two q11EdgeS002G023082P03AtanDown
  have hBridge10 : (q11EdgeS002G023082P03AtanDown ^ 2) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10100469213383794830847168745826539997831841 : Int) * (3178123536520220736721 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (32100538936952918088324822910300954242065651084056230067691733361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P03AtanP2 * (q11EdgeS002G023082P03AtanDown ^ 2)) = N3.frac (32100538936952918088324822910300954242065651084056230067691733361) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32100538936952918088324822910300954242065651084056230067691733361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (32100538936952918088324822910300954242065651084056230067691733361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P03AtanP2 * (q11EdgeS002G023082P03AtanDown ^ 2)) = q11EdgeS002G023082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P03AtanDown ^ 2) 2 q11EdgeS002G023082P03AtanP2 q11EdgeS002G023082P03AtanP3 q11EdgeS002G023082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e2b67fdb5e4056b7 : q11EdgeS002G023082P03AtanP4 = N3.frac (102019478330513855115308039723058585843116508683039722301358235290034949724980913449281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P03AtanP4_exact : (q11EdgeS002G023082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G023082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G023082P03AtanP4 = N3.frac (102019478330513855115308039723058585843116508683039722301358235290034949724980913449281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e2b67fdb5e4056b7
  have hBridge2 : q11EdgeS002G023082P03AtanP3 = N3.frac (32100538936952918088324822910300954242065651084056230067691733361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a2d551b20628f07c
  have hBridge3 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56374848439 : Int) * (56374848439 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3178123536520220736721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P03AtanDown ^ 2) = (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) := pow_two q11EdgeS002G023082P03AtanDown
  have hBridge10 : (q11EdgeS002G023082P03AtanDown ^ 2) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (32100538936952918088324822910300954242065651084056230067691733361 : Int) * (3178123536520220736721 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (102019478330513855115308039723058585843116508683039722301358235290034949724980913449281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P03AtanP3 * (q11EdgeS002G023082P03AtanDown ^ 2)) = N3.frac (102019478330513855115308039723058585843116508683039722301358235290034949724980913449281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102019478330513855115308039723058585843116508683039722301358235290034949724980913449281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (102019478330513855115308039723058585843116508683039722301358235290034949724980913449281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P03AtanP3 * (q11EdgeS002G023082P03AtanDown ^ 2)) = q11EdgeS002G023082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P03AtanDown ^ 2) 3 q11EdgeS002G023082P03AtanP3 q11EdgeS002G023082P03AtanP4 q11EdgeS002G023082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_d860867a4ff923e8 : q11EdgeS002G023082P03AtanP5 = N3.frac (324230505265720718093046487776458816404468850174467396542579010156005694725061010839706655509864499087747601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P03AtanP5_exact : (q11EdgeS002G023082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G023082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G023082P03AtanP5 = N3.frac (324230505265720718093046487776458816404468850174467396542579010156005694725061010839706655509864499087747601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d860867a4ff923e8
  have hBridge2 : q11EdgeS002G023082P03AtanP4 = N3.frac (102019478330513855115308039723058585843116508683039722301358235290034949724980913449281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e2b67fdb5e4056b7
  have hBridge3 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56374848439 : Int) * (56374848439 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3178123536520220736721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P03AtanDown ^ 2) = (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) := pow_two q11EdgeS002G023082P03AtanDown
  have hBridge10 : (q11EdgeS002G023082P03AtanDown ^ 2) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (102019478330513855115308039723058585843116508683039722301358235290034949724980913449281 : Int) * (3178123536520220736721 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (324230505265720718093046487776458816404468850174467396542579010156005694725061010839706655509864499087747601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P03AtanP4 * (q11EdgeS002G023082P03AtanDown ^ 2)) = N3.frac (324230505265720718093046487776458816404468850174467396542579010156005694725061010839706655509864499087747601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324230505265720718093046487776458816404468850174467396542579010156005694725061010839706655509864499087747601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (324230505265720718093046487776458816404468850174467396542579010156005694725061010839706655509864499087747601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P03AtanP4 * (q11EdgeS002G023082P03AtanDown ^ 2)) = q11EdgeS002G023082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P03AtanDown ^ 2) 4 q11EdgeS002G023082P03AtanP4 q11EdgeS002G023082P03AtanP5 q11EdgeS002G023082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_29fdb07afbb10a82 : q11EdgeS002G023082P03AtanP6 = N3.frac (1030444600042830380491087382577897869248116274948781004771072576729560031064455671238165507812449607890489843563948825416720356321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P03AtanP6_exact : (q11EdgeS002G023082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G023082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G023082P03AtanP6 = N3.frac (1030444600042830380491087382577897869248116274948781004771072576729560031064455671238165507812449607890489843563948825416720356321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_29fdb07afbb10a82
  have hBridge2 : q11EdgeS002G023082P03AtanP5 = N3.frac (324230505265720718093046487776458816404468850174467396542579010156005694725061010839706655509864499087747601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_d860867a4ff923e8
  have hBridge3 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (56374848439 : Int) * (56374848439 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (3178123536520220736721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G023082P03AtanDown ^ 2) = (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanDown) := pow_two q11EdgeS002G023082P03AtanDown
  have hBridge10 : (q11EdgeS002G023082P03AtanDown ^ 2) = N3.frac (3178123536520220736721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (324230505265720718093046487776458816404468850174467396542579010156005694725061010839706655509864499087747601 : Int) * (3178123536520220736721 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (1030444600042830380491087382577897869248116274948781004771072576729560031064455671238165507812449607890489843563948825416720356321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G023082P03AtanP5 * (q11EdgeS002G023082P03AtanDown ^ 2)) = N3.frac (1030444600042830380491087382577897869248116274948781004771072576729560031064455671238165507812449607890489843563948825416720356321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1030444600042830380491087382577897869248116274948781004771072576729560031064455671238165507812449607890489843563948825416720356321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (1030444600042830380491087382577897869248116274948781004771072576729560031064455671238165507812449607890489843563948825416720356321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G023082P03AtanP5 * (q11EdgeS002G023082P03AtanDown ^ 2)) = q11EdgeS002G023082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G023082P03AtanDown ^ 2) 5 q11EdgeS002G023082P03AtanP5 q11EdgeS002G023082P03AtanP6 q11EdgeS002G023082P03AtanP5_exact hBridge19
def q11EdgeS002G023082P03AtanSeries : QI := ⟨((21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291 : Rat) / (495 * 2 ^ 507)), ((21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021 : Rat) / (495 * 2 ^ 507))⟩
def q11EdgeS002G023082P03AtanShifted : QI := ⟨((21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291 : Rat) / (495 * 2 ^ 507)), ((21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021 : Rat) / (495 * 2 ^ 507))⟩
def q11EdgeS002G023082P03AtanPositive : QI := ⟨((5809637707779170400476716897636144423744597131517671201446607582005133079989300846586320897572263718958048087264261130316052429725824217073326968224064278988819478057431 : Rat) / (9441375732421875 * 2 ^ 507)), ((5809637707782852630712659007067879472633032765246728236852652131755299075382129628991147237779436839071979985738065418648899540660749640044552794131855821471563589643817 : Rat) / (9441375732421875 * 2 ^ 507))⟩
def q11EdgeS002G023082P03AtanValue : QI := ⟨((201843982743 : Rat) / 137438953472), ((807375930973 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_dfc8ddb10cdef6fe : q11EdgeS002G023082P03AtanSeries.lo = N3.frac (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ff2db4d5fc0c0b58 : q11EdgeS002G023082P03AtanSeries.hi = N3.frac (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P03AtanSeries_exact : atser q11EdgeS002G023082P03AtanRatio = q11EdgeS002G023082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G023082P03AtanRatio q11EdgeS002G023082P03AtanDown q11EdgeS002G023082P03AtanUp q11EdgeS002G023082P03AtanH0 q11EdgeS002G023082P03AtanP6 q11EdgeS002G023082P03AtanSeries
    q11EdgeS002G023082P03AtanDown_exact q11EdgeS002G023082P03AtanUp_exact q11EdgeS002G023082P03AtanH0_exact q11EdgeS002G023082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P03AtanDown = N3.frac (56374848439) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G023082P03AtanUp = N3.frac (112749696879) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G023082P03AtanH0 = N3.frac (1243907600435694409990650383497937854029662844183146396890956893844136951176484864808913100695010317772092142641907211011) (((495 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_a931b9a254a8b874
  have hBridge7 : q11EdgeS002G023082P03AtanP6 = N3.frac (1030444600042830380491087382577897869248116274948781004771072576729560031064455671238165507812449607890489843563948825416720356321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_29fdb07afbb10a82
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (56374848439 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56374848439 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G023082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (56374848439 : Int) * (1243907600435694409990650383497937854029662844183146396890956893844136951176484864808913100695010317772092142641907211011 : Int) * (((495 * 2 ^ 429 : Nat) : Int) : Int) = (70125102446682442728942442776733473189963148251094550882876635700145432711333876994379880748002752227942922685380288070646316961829 : Int) * 549755813888 * ((495 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanH0) = N3.frac (70125102446682442728942442776733473189963148251094550882876635700145432711333876994379880748002752227942922685380288070646316961829) (((495 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (56374848439 : Int) * (1030444600042830380491087382577897869248116274948781004771072576729560031064455671238165507812449607890489843563948825416720356321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (58091158152200535608769753583134201490083593886486781631771352404598145042410820306085591975324317082151343440386434637219681104042450632919 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanP6) = N3.frac (58091158152200535608769753583134201490083593886486781631771352404598145042410820306085591975324317082151343440386434637219681104042450632919) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (58091158152200535608769753583134201490083593886486781631771352404598145042410820306085591975324317082151343440386434637219681104042450632919 : Int) * 1 * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (4468550627092348892982288737164169345391045683575906279367027108046011157108524638929660921178793621703949495414341125939975469541726971763 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanP6) / (13 : Rat)) = N3.frac (4468550627092348892982288737164169345391045683575906279367027108046011157108524638929660921178793621703949495414341125939975469541726971763) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : ((70125102446682442728942442776733473189963148251094550882876635700145432711333876994379880748002752227942922685380288070646316961829 : Int) * ((1 * 2 ^ 507 : Nat) : Int) - (4468550627092348892982288737164169345391045683575906279367027108046011157108524638929660921178793621703949495414341125939975469541726971763 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanH0) - ((q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanP6) / (13 : Rat))) = N3.frac (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt37 : ((70125102446682442728942442776733473189963148251094550882876635700145432711333876994379880748002752227942922685380288070646316961829 : Int) * ((1 * 2 ^ 507 : Nat) : Int) + (4468550627092348892982288737164169345391045683575906279367027108046011157108524638929660921178793621703949495414341125939975469541726971763 : Int) * ((495 * 2 ^ 429 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (21194011737731064370559863412177968331637486537444375976594373692151121320469554752348163238704715311697636730684206937210979672714146615837143486371661661 : Int) * ((495 * 2 ^ 429 : Nat) : Int) * ((1 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanH0) + ((q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanP6) / (13 : Rat))) = N3.frac (21194011737731064370559863412177968331637486537444375976594373692151121320469554752348163238704715311697636730684206937210979672714146615837143486371661661) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((112749696879 : Int) * 549755813888 - (56374848439 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS002G023082P03AtanUp - q11EdgeS002G023082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt47 : ((21194011737731064370559863412177968331637486537444375976594373692151121320469554752348163238704715311697636730684206937210979672714146615837143486371661661 : Int) * 1099511627776 + (1 : Int) * ((495 * 2 ^ 507 : Nat) : Int)) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021 : Int) * ((495 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanH0) + ((q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P03AtanUp - q11EdgeS002G023082P03AtanDown)) = N3.frac (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G023082P03AtanSeries.lo = N3.frac (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfc8ddb10cdef6fe
  have hBridge52 : q11EdgeS002G023082P03AtanSeries.hi = N3.frac (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff2db4d5fc0c0b58
  have hInt53 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt54 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt55 : (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanH0) - ((q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanP6) / (13 : Rat))) = q11EdgeS002G023082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt58 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt59 : (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanH0) + ((q11EdgeS002G023082P03AtanDown * q11EdgeS002G023082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G023082P03AtanUp - q11EdgeS002G023082P03AtanDown)) = q11EdgeS002G023082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_db310dc61c86bb05 : q11EdgeS002G023082P03AtanShifted.lo = N3.frac (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7fd6e8ad167f80c9 : q11EdgeS002G023082P03AtanShifted.hi = N3.frac (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021) (((495 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P03AtanShifted_exact : atanS q11EdgeS002G023082P03AtanReduced = q11EdgeS002G023082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G023082P03AtanReduced q11EdgeS002G023082P03AtanRatio q11EdgeS002G023082P03AtanIndex q11EdgeS002G023082P03AtanSeries q11EdgeS002G023082P03AtanShifted
    q11EdgeS002G023082P03AtanIndex_exact q11EdgeS002G023082P03AtanRatio_exact q11EdgeS002G023082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P03AtanSeries.lo = N3.frac (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dfc8ddb10cdef6fe
  have hBridge5 : q11EdgeS002G023082P03AtanSeries.hi = N3.frac (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_ff2db4d5fc0c0b58
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt8 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt9 : ((0 : Int) * ((495 * 2 ^ 507 : Nat) : Int) + (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291 : Int) * 1) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291 : Int) * 1 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G023082P03AtanSeries.lo) = N3.frac (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt13 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : ((0 : Int) * ((495 * 2 ^ 507 : Nat) : Int) + (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021 : Int) * 1) * (((495 * 2 ^ 507 : Nat) : Int) : Int) = (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021 : Int) * 1 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G023082P03AtanSeries.hi) = N3.frac (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021) (((495 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G023082P03AtanShifted.lo = N3.frac (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db310dc61c86bb05
  have hBridge17 : q11EdgeS002G023082P03AtanShifted.hi = N3.frac (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7fd6e8ad167f80c9
  have hInt18 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt19 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt20 : (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G023082P03AtanSeries.lo) = q11EdgeS002G023082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt24 : (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021 : Int) * ((495 * 2 ^ 507 : Nat) : Int) = (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021 : Int) * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G023082P03AtanSeries.hi) = q11EdgeS002G023082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G023082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_69061de22a8c2b34 : q11EdgeS002G023082P03AtanPositive.lo = N3.frac (5809637707779170400476716897636144423744597131517671201446607582005133079989300846586320897572263718958048087264261130316052429725824217073326968224064278988819478057431) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fb9c11a4cb62b413 : q11EdgeS002G023082P03AtanPositive.hi = N3.frac (5809637707782852630712659007067879472633032765246728236852652131755299075382129628991147237779436839071979985738065418648899540660749640044552794131855821471563589643817) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS002G023082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G023082P03AtanPositive_exact : atanP q11EdgeS002G023082P03AtanMagnitude = q11EdgeS002G023082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G023082P03AtanMagnitude q11EdgeS002G023082P03AtanReduced q11EdgeS002G023082P03AtanShifted q11EdgeS002G023082P03AtanPositive
    q11EdgeS002G023082P03AtanReduced_exact q11EdgeS002G023082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P03AtanMagnitude = N3.frac (740205955699016383757) (75904606212500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75904606212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75904606212499999999 rfl
  have hInt7 : (1 : Int) * 75904606212500000000 < (740205955699016383757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 664301349486516383756 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G023082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G023082P03AtanShifted.lo = N3.frac (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_db310dc61c86bb05
  have hBridge24 : q11EdgeS002G023082P03AtanShifted.hi = N3.frac (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021) (((495 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7fd6e8ad167f80c9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt33 : ((157079632679489661923 : Int) * ((495 * 2 ^ 507 : Nat) : Int) - (21194011737919695416996193509166968652529529667491440927841829834689607977575824162835929838065012128227962478453263862370293183252873025500381731150301021 : Int) * 100000000000000000000) * (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) = (5809637707779170400476716897636144423744597131517671201446607582005133079989300846586320897572263718958048087264261130316052429725824217073326968224064278988819478057431 : Int) * 100000000000000000000 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P03AtanShifted.hi) = N3.frac (5809637707779170400476716897636144423744597131517671201446607582005133079989300846586320897572263718958048087264261130316052429725824217073326968224064278988819478057431) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((495 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt42 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt43 : ((314159265358979323847 : Int) * ((495 * 2 ^ 507 : Nat) : Int) - (21194011737726640505439041986773915865787694009792438841367633544934547963632589201302625799312174947385669724998720027210519474999466040122297176669616291 : Int) * 200000000000000000000) * (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) = (5809637707782852630712659007067879472633032765246728236852652131755299075382129628991147237779436839071979985738065418648899540660749640044552794131855821471563589643817 : Int) * 200000000000000000000 * ((495 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P03AtanShifted.lo) = N3.frac (5809637707782852630712659007067879472633032765246728236852652131755299075382129628991147237779436839071979985738065418648899540660749640044552794131855821471563589643817) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G023082P03AtanPositive.lo = N3.frac (5809637707779170400476716897636144423744597131517671201446607582005133079989300846586320897572263718958048087264261130316052429725824217073326968224064278988819478057431) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69061de22a8c2b34
  have hBridge46 : q11EdgeS002G023082P03AtanPositive.hi = N3.frac (5809637707782852630712659007067879472633032765246728236852652131755299075382129628991147237779436839071979985738065418648899540660749640044552794131855821471563589643817) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb9c11a4cb62b413
  have hInt47 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt48 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt49 : (5809637707779170400476716897636144423744597131517671201446607582005133079989300846586320897572263718958048087264261130316052429725824217073326968224064278988819478057431 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) = (5809637707779170400476716897636144423744597131517671201446607582005133079989300846586320897572263718958048087264261130316052429725824217073326968224064278988819478057431 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G023082P03AtanShifted.hi) = q11EdgeS002G023082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt52 : (((9441375732421875 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt53 : (5809637707782852630712659007067879472633032765246728236852652131755299075382129628991147237779436839071979985738065418648899540660749640044552794131855821471563589643817 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) = (5809637707782852630712659007067879472633032765246728236852652131755299075382129628991147237779436839071979985738065418648899540660749640044552794131855821471563589643817 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G023082P03AtanShifted.lo) = q11EdgeS002G023082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G023082P03AtanValue_exact : atanI q11EdgeS002G023082P03AtanArgument = q11EdgeS002G023082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G023082P03AtanArgument q11EdgeS002G023082P03AtanMagnitude q11EdgeS002G023082P03AtanPositive q11EdgeS002G023082P03AtanValue
    q11EdgeS002G023082P03AtanMagnitude_exact q11EdgeS002G023082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P03AtanArgument = N3.frac (740205955699016383757) (75904606212500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (75904606212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75904606212499999999 rfl
  have hInt7 : (0 : Int) * 75904606212500000000 ≤ (740205955699016383757 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740205955699016383757 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G023082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G023082P03AtanPositive.lo = N3.frac (5809637707779170400476716897636144423744597131517671201446607582005133079989300846586320897572263718958048087264261130316052429725824217073326968224064278988819478057431) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_69061de22a8c2b34
  have hBridge10 : q11EdgeS002G023082P03AtanPositive.hi = N3.frac (5809637707782852630712659007067879472633032765246728236852652131755299075382129628991147237779436839071979985738065418648899540660749640044552794131855821471563589643817) (((9441375732421875 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_fb9c11a4cb62b413
  have hInt11 : 0 < ((9441375732421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt12 : (1614751861944 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) ≤ (5809637707779170400476716897636144423744597131517671201446607582005133079989300846586320897572263718958048087264261130316052429725824217073326968224064278988819478057431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2168856422788757143332040333462008439091510198197705309304369988621013863577152888188512346129040358905877078909137306029348824090196526839741656575899623540673222803456 rfl
  have hInt13 : (5809637707779170400476716897636144423744597131517671201446607582005133079989300846586320897572263718958048087264261130316052429725824217073326968224064278988819478057431 : Int) * 1099511627776 < ((1614751861944 : Int)+1) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1787023340171668212274719676131891903553113368187346133064353710616257203855254105627939547673016666947855608207909166503762850690597588300389254451300376459326777196543 rfl
  have hBridge14 : (rdn q11EdgeS002G023082P03AtanPositive.lo) = N3.frac (1614751861944) 1099511627776 := root129_rdn_cert (1614751861944 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((9441375732421875 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 9441375732421875 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9441375732421874)
  have hInt16 : ((1614751861946 : Int)-1) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) < (5809637707782852630712659007067879472633032765246728236852652131755299075382129628991147237779436839071979985738065418648899540660749640044552794131855821471563589643817 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2261631620395045069915406279142911160084516580657561872313674009956233895339463014161734820229011599594667551890063066094938169567212665665482502036534145166925723860991 rfl
  have hInt17 : (5809637707782852630712659007067879472633032765246728236852652131755299075382129628991147237779436839071979985738065418648899540660749640044552794131855821471563589643817 : Int) * 1099511627776 ≤ (1614751861946 : Int) * ((9441375732421875 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1694248142565380285691353730450989182560106985727489570055049689281037172092943979654717073573045426259065135226983406438173505213581449474648408990665854833074276139008 rfl
  have hBridge18 : (rup q11EdgeS002G023082P03AtanPositive.hi) = N3.frac (1614751861946) 1099511627776 := root129_rup_cert (1614751861946 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G023082P03AtanValue.lo = N3.frac (201843982743) (137438953472) := rfl
  have hBridge20 : q11EdgeS002G023082P03AtanValue.hi = N3.frac (807375930973) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1614751861944 : Int) * 137438953472 = (201843982743 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G023082P03AtanPositive.lo) = q11EdgeS002G023082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1614751861946 : Int) * 549755813888 = (807375930973 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G023082P03AtanPositive.hi) = q11EdgeS002G023082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G023082P03 : EV := ⟨⟨((-133849576419 : Rat) / 274877906944), ((-535398305669 : Rat) / 1099511627776)⟩, ⟨((1261280279981 : Rat) / 2199023255552), ((315320069997 : Rat) / 549755813888)⟩, ⟨((201843982743 : Rat) / 137438953472), ((807375930973 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS002G023082P03AtU_exact : edge q11EdgeS002G023082P03U q11EdgeS002G023082Y = q11EdgeS002G023082P03 := by
  refine q11Edge082_exact q11EdgeS002G023082P03U q11EdgeS002G023082Y q11EdgeS002G023082P03LogArgument q11EdgeS002G023082P03AtanArgument q11EdgeS002G023082P03LogValue q11EdgeS002G023082P03AtanValue q11EdgeS002G023082P03
    q11EdgeS002G023082P03LogArgument_exact q11EdgeS002G023082P03AtanArgument_exact q11EdgeS002G023082P03LogValue_exact q11EdgeS002G023082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G023082P03U = N3.frac (2220617867097049151271) (1257910388161701301250) := rfl
  have hBridge5 : q11EdgeS002G023082Y = N3.frac (182171054910000000) (1006328310529361041) := rfl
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
  have hInt17 : 0 < (1257910388161701301250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1257910388161701301249 rfl
  have hInt18 : (0 : Int) * 1257910388161701301250 ≤ (2220617867097049151271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2220617867097049151271 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G023082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1006328310529361041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1006328310529361040 rfl
  have hInt22 : (0 : Int) * 1006328310529361041 ≤ (182171054910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 182171054910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G023082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G023082P03LogValue.lo = N3.frac (1261280279981) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G023082P03LogValue.hi = N3.frac (315320069997) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1261280279981 : Int) * (2199023255552 : Int) = (1261280279981 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P03LogValue.lo) = N3.frac (1261280279981) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (315320069997 : Int) * (549755813888 : Int) = (315320069997 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P03LogValue.hi) = N3.frac (315320069997) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G023082P03AtanValue.lo = N3.frac (201843982743) (137438953472) := rfl
  have hBridge37 : q11EdgeS002G023082P03AtanValue.hi = N3.frac (807375930973) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1261280279981 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-937742975571 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P03LogValue.lo) - (1 : Rat)) = N3.frac (-937742975571) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1257910388161701301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2766174196968024396077769687040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2220617867097049151271 : Int) * (-937742975571 : Int) * (2766174196968024396077769687040000 : Int) = (-2082368806297714286946507636600741 : Int) * 1257910388161701301250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P03LogValue.lo) - (1 : Rat))) = N3.frac (-2082368806297714286946507636600741) (2766174196968024396077769687040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1080536795690634529717878784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (182171054910000000 : Int) * (201843982743 : Int) * (1080536795690634529717878784 : Int) = (287266650496313636079140625 : Int) * 1006328310529361041 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS002G023082Y * q11EdgeS002G023082P03AtanValue.lo) = N3.frac (287266650496313636079140625) (1080536795690634529717878784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2766174196968024396077769687040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1080536795690634529717878784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2766174196968024396077769687040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2082368806297714286946507636600741 : Int) * 1080536795690634529717878784 + (287266650496313636079140625 : Int) * 2766174196968024396077769687040000) * (2766174196968024396077769687040000 : Int) = (-1346966181027151378583907636600741 : Int) * 2766174196968024396077769687040000 * 1080536795690634529717878784 := rfl
  have hBridge57 : ((q11EdgeS002G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P03AtanValue.lo)) = N3.frac (-1346966181027151378583907636600741) (2766174196968024396077769687040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((315320069997 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-234435743891 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P03LogValue.hi) - (1 : Rat)) = N3.frac (-234435743891) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1257910388161701301250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (691543549242006099019442421760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2220617867097049151271 : Int) * (-234435743891 : Int) * (691543549242006099019442421760000 : Int) = (-520592201570542490469207073135461 : Int) * 1257910388161701301250 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS002G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P03LogValue.hi) - (1 : Rat))) = N3.frac (-520592201570542490469207073135461) (691543549242006099019442421760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1006328310529361041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (182171054910000000 : Int) * (807375930973 : Int) * (4322147182762538118871515136 : Int) = (1149066601986677755683046875 : Int) * 1006328310529361041 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS002G023082Y * q11EdgeS002G023082P03AtanValue.hi) = N3.frac (1149066601986677755683046875) (4322147182762538118871515136) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (691543549242006099019442421760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4322147182762538118871515136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (691543549242006099019442421760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-520592201570542490469207073135461 : Int) * 4322147182762538118871515136 + (1149066601986677755683046875 : Int) * 691543549242006099019442421760000) * (691543549242006099019442421760000 : Int) = (-336741545252674049559919573135461 : Int) * 691543549242006099019442421760000 * 4322147182762538118871515136 := rfl
  have hBridge77 : ((q11EdgeS002G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P03AtanValue.hi)) = N3.frac (-336741545252674049559919573135461) (691543549242006099019442421760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2766174196968024396077769687040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-535398305676 : Int) * 2766174196968024396077769687040000 ≤ (-1346966181027151378583907636600741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 964658089916319052450963321257984 rfl
  have hInt80 : (-1346966181027151378583907636600741 : Int) * 1099511627776 < ((-535398305676 : Int)+1) * 2766174196968024396077769687040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1801516107051705343626806365782015 rfl
  have hBridge81 : (rdn ((q11EdgeS002G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P03AtanValue.lo))) = N3.frac (-535398305676) 1099511627776 := root129_rdn_cert (-535398305676 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (691543549242006099019442421760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-535398305669 : Int)-1) * 691543549242006099019442421760000 < (-336741545252674049559919573135461 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 615068758434854692611735121035263 rfl
  have hInt84 : (-336741545252674049559919573135461 : Int) * 1099511627776 ≤ (-535398305669 : Int) * 691543549242006099019442421760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76474790807151406407707300724736 rfl
  have hBridge85 : (rup ((q11EdgeS002G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P03AtanValue.hi))) = N3.frac (-535398305669) 1099511627776 := root129_rup_cert (-535398305669 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G023082P03.g.lo = N3.frac (-133849576419) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-535398305676 : Int) * 274877906944 = (-133849576419 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P03AtanValue.lo))) = q11EdgeS002G023082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G023082P03.g.hi = N3.frac (-535398305669) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-535398305669 : Int) * 1099511627776 = (-535398305669 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G023082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G023082Y * q11EdgeS002G023082P03AtanValue.hi))) = q11EdgeS002G023082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G023082P03.l.lo = N3.frac (1261280279981) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1261280279981 : Int) * 2199023255552 = (1261280279981 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P03LogValue.lo) = q11EdgeS002G023082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G023082P03.l.hi = N3.frac (315320069997) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (315320069997 : Int) * 549755813888 = (315320069997 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G023082P03LogValue.hi) = q11EdgeS002G023082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G023082P03.a.lo = N3.frac (201843982743) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (201843982743 : Int) * 137438953472 = (201843982743 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS002G023082P03AtanValue.lo = q11EdgeS002G023082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G023082P03.a.hi = N3.frac (807375930973) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (807375930973 : Int) * 549755813888 = (807375930973 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS002G023082P03AtanValue.hi = q11EdgeS002G023082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G023082P03_exact : edge (q11EdgeS002G023082X - pinnedEdge 3) q11EdgeS002G023082Y = q11EdgeS002G023082P03 := by
  rw [q11EdgeS002G023082P03U_exact]
  exact q11EdgeS002G023082P03AtU_exact

end Li2Lean.P0.Q11Data
end
