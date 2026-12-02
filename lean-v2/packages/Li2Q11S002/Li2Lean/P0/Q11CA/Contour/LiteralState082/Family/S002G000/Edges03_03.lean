/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G000.Coordinates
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
def q11EdgeS002G000082P03U : Rat := ((34735103194597119639 : Rat) / 19605895969301961250)
def q11EdgeS002G000082P03LogArgument : Rat := ((1214172919869319131491424762045279490321 : Rat) / 384391156759090890669429583096501562500)
def q11EdgeS002G000082P03AtanArgument : Rat := ((34735103194597119639 : Rat) / 2765054417187500000)
theorem q11EdgeS002G000082P03U_exact : q11EdgeS002G000082X - pinnedEdge 3 = q11EdgeS002G000082P03U := by
  have hBridge1 : q11EdgeS002G000082X = N3.frac (187955152701643381681) (78423583877207845000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78423583877207845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19605895969301961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187955152701643381681 : Int) * 32 - (20 : Int) * 78423583877207845000) * (19605895969301961250 : Int) = (34735103194597119639 : Int) * 78423583877207845000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G000082X - pinnedEdge 3) = N3.frac (34735103194597119639) (19605895969301961250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G000082P03U = N3.frac (34735103194597119639) (19605895969301961250) := rfl
  have hInt9 : (19605895969301961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19605895969301961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34735103194597119639 : Int) * 19605895969301961250 = (34735103194597119639 : Int) * 19605895969301961250 := rfl
  have hBridge12 : (q11EdgeS002G000082X - pinnedEdge 3) = q11EdgeS002G000082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G000082P03LogArgument_exact : q11EdgeS002G000082P03U ^ 2 + q11EdgeS002G000082Y ^ 2 = q11EdgeS002G000082P03LogArgument := by
  have hBridge1 : q11EdgeS002G000082P03U = N3.frac (34735103194597119639) (19605895969301961250) := rfl
  have hInt2 : (19605895969301961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (19605895969301961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (384391156759090890669429583096501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34735103194597119639 : Int) * (34735103194597119639 : Int) * (384391156759090890669429583096501562500 : Int) = (1206527393939311026196014605795279490321 : Int) * 19605895969301961250 * 19605895969301961250 := rfl
  have hBridge6 : (q11EdgeS002G000082P03U * q11EdgeS002G000082P03U) = N3.frac (1206527393939311026196014605795279490321) (384391156759090890669429583096501562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03U ^ 2) = (q11EdgeS002G000082P03U * q11EdgeS002G000082P03U) := pow_two q11EdgeS002G000082P03U
  have hBridge8 : (q11EdgeS002G000082P03U ^ 2) = N3.frac (1206527393939311026196014605795279490321) (384391156759090890669429583096501562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt10 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (246010340325818170028434933181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2212043533750000 : Int) * (2212043533750000 : Int) * (246010340325818170028434933181761 : Int) = (4893136595205187389062500000000 : Int) * 15684716775441569 * 15684716775441569 := rfl
  have hBridge14 : (q11EdgeS002G000082Y * q11EdgeS002G000082Y) = N3.frac (4893136595205187389062500000000) (246010340325818170028434933181761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G000082Y ^ 2) = (q11EdgeS002G000082Y * q11EdgeS002G000082Y) := pow_two q11EdgeS002G000082Y
  have hBridge16 : (q11EdgeS002G000082Y ^ 2) = N3.frac (4893136595205187389062500000000) (246010340325818170028434933181761) := hBridge15.trans hBridge14
  have hInt17 : (384391156759090890669429583096501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246010340325818170028434933181761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (384391156759090890669429583096501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1206527393939311026196014605795279490321 : Int) * 246010340325818170028434933181761 + (4893136595205187389062500000000 : Int) * 384391156759090890669429583096501562500) * (384391156759090890669429583096501562500 : Int) = (1214172919869319131491424762045279490321 : Int) * 384391156759090890669429583096501562500 * 246010340325818170028434933181761 := rfl
  have hBridge21 : ((q11EdgeS002G000082P03U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = N3.frac (1214172919869319131491424762045279490321) (384391156759090890669429583096501562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G000082P03LogArgument = N3.frac (1214172919869319131491424762045279490321) (384391156759090890669429583096501562500) := rfl
  have hInt23 : (384391156759090890669429583096501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384391156759090890669429583096501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1214172919869319131491424762045279490321 : Int) * 384391156759090890669429583096501562500 = (1214172919869319131491424762045279490321 : Int) * 384391156759090890669429583096501562500 := rfl
  have hBridge26 : ((q11EdgeS002G000082P03U ^ 2) + (q11EdgeS002G000082Y ^ 2)) = q11EdgeS002G000082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G000082P03AtanArgument_exact : q11EdgeS002G000082P03U / q11EdgeS002G000082Y = q11EdgeS002G000082P03AtanArgument := by
  have hBridge1 : q11EdgeS002G000082P03U = N3.frac (34735103194597119639) (19605895969301961250) := rfl
  have hBridge2 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
  have hInt3 : (19605895969301961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2765054417187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2212043533750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34735103194597119639 : Int) * 15684716775441569 * (2765054417187500000 : Int) = (34735103194597119639 : Int) * 19605895969301961250 * (2212043533750000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G000082P03U / q11EdgeS002G000082Y) = N3.frac (34735103194597119639) (2765054417187500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G000082P03AtanArgument = N3.frac (34735103194597119639) (2765054417187500000) := rfl
  have hInt10 : (2765054417187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2765054417187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34735103194597119639 : Int) * 2765054417187500000 = (34735103194597119639 : Int) * 2765054417187500000 := rfl
  have hBridge13 : (q11EdgeS002G000082P03U / q11EdgeS002G000082Y) = q11EdgeS002G000082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G000082P03LogK : Int := 2
def q11EdgeS002G000082P03LogDown : Rat := ((217063598507 : Rat) / 274877906944)
def q11EdgeS002G000082P03LogUp : Rat := ((868254394029 : Rat) / 1099511627776)
def q11EdgeS002G000082P03LogY : Rat := ((-57814308437 : Rat) / 491941505451)
theorem q11EdgeS002G000082P03LogK_exact : logRed q11EdgeS002G000082P03LogArgument = q11EdgeS002G000082P03LogK := by
  have hBridge1 : q11EdgeS002G000082P03LogArgument = N3.frac (1214172919869319131491424762045279490321) (384391156759090890669429583096501562500) := rfl
  have hInt2 : (384391156759090890669429583096501562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (19244531253519393650445799653626566581 : Int) * 1214172919869319131491424762045279490321 + (-60787529298563650226385994220739161825 : Int) * 384391156759090890669429583096501562500 = 1 := rfl
  have hBridge4 : q11EdgeS002G000082P03LogArgument.num = (1214172919869319131491424762045279490321 : Int) ∧ q11EdgeS002G000082P03LogArgument.den = (384391156759090890669429583096501562500 : Nat) := N3.canonical hInt2 (19244531253519393650445799653626566581) (-60787529298563650226385994220739161825) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1214172919869319131491424762045279490321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1214172919869319131491424762045279490321 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1214172919869319131491424762045279490321 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 384391156759090890669429583096501562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (384391156759090890669429583096501562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 384391156759090890669429583096501562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (384391156759090890669429583096501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (768782313518181781338859166193003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1214172919869319131491424762045279490321 : Int) * 1 * (768782313518181781338859166193003125000 : Int) = (1214172919869319131491424762045279490321 : Int) * 384391156759090890669429583096501562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G000082P03LogArgument / pow2z (1 : Int)) = N3.frac (1214172919869319131491424762045279490321) (768782313518181781338859166193003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (768782313518181781338859166193003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 768782313518181781338859166193003124999 rfl
  have hInt41 : (4 : Int) * 768782313518181781338859166193003125000 < (1214172919869319131491424762045279490321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 567389505535230269118837621363825970962 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS002G000082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G000082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G000082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1214172919869319131491424762045279490321 : Int) - (Nat.log2 384391156759090890669429583096501562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS002G000082P03LogArgument (1) he hBridge42
theorem q11EdgeS002G000082P03LogDown_exact : rdn (q11EdgeS002G000082P03LogArgument / pow2z q11EdgeS002G000082P03LogK) = q11EdgeS002G000082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G000082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P03LogArgument = N3.frac (1214172919869319131491424762045279490321) (384391156759090890669429583096501562500) := rfl
  have hInt10 : (384391156759090890669429583096501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1214172919869319131491424762045279490321 : Int) * 1 * (1537564627036363562677718332386006250000 : Int) = (1214172919869319131491424762045279490321 : Int) * 384391156759090890669429583096501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P03LogArgument / pow2z q11EdgeS002G000082P03LogK) = N3.frac (1214172919869319131491424762045279490321) (1537564627036363562677718332386006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1537564627036363562677718332386006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (868254394028 : Int) * 1537564627036363562677718332386006250000 ≤ (1214172919869319131491424762045279490321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 708220833513494958360171438939671756096 rfl
  have hInt18 : (1214172919869319131491424762045279490321 : Int) * 1099511627776 < ((868254394028 : Int)+1) * 1537564627036363562677718332386006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 829343793522868604317546893446334493903 rfl
  have hBridge19 : (rdn (q11EdgeS002G000082P03LogArgument / pow2z q11EdgeS002G000082P03LogK)) = N3.frac (868254394028) 1099511627776 := root129_rdn_cert (868254394028 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P03LogDown = N3.frac (217063598507) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868254394028 : Int) * 274877906944 = (217063598507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G000082P03LogArgument / pow2z q11EdgeS002G000082P03LogK)) = q11EdgeS002G000082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P03LogUp_exact : rup (q11EdgeS002G000082P03LogArgument / pow2z q11EdgeS002G000082P03LogK) = q11EdgeS002G000082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G000082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G000082P03LogK]
  have hBridge8 : pow2z q11EdgeS002G000082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P03LogArgument = N3.frac (1214172919869319131491424762045279490321) (384391156759090890669429583096501562500) := rfl
  have hInt10 : (384391156759090890669429583096501562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1537564627036363562677718332386006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1214172919869319131491424762045279490321 : Int) * 1 * (1537564627036363562677718332386006250000 : Int) = (1214172919869319131491424762045279490321 : Int) * 384391156759090890669429583096501562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P03LogArgument / pow2z q11EdgeS002G000082P03LogK) = N3.frac (1214172919869319131491424762045279490321) (1537564627036363562677718332386006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1537564627036363562677718332386006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((868254394029 : Int)-1) * 1537564627036363562677718332386006250000 < (1214172919869319131491424762045279490321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708220833513494958360171438939671756095 rfl
  have hInt18 : (1214172919869319131491424762045279490321 : Int) * 1099511627776 ≤ (868254394029 : Int) * 1537564627036363562677718332386006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 829343793522868604317546893446334493904 rfl
  have hBridge19 : (rup (q11EdgeS002G000082P03LogArgument / pow2z q11EdgeS002G000082P03LogK)) = N3.frac (868254394029) 1099511627776 := root129_rup_cert (868254394029 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G000082P03LogUp = N3.frac (868254394029) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (868254394029 : Int) * 1099511627776 = (868254394029 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G000082P03LogArgument / pow2z q11EdgeS002G000082P03LogK)) = q11EdgeS002G000082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G000082P03LogY_exact : logCoordinate q11EdgeS002G000082P03LogDown = q11EdgeS002G000082P03LogY := by
  have hBridge1 : q11EdgeS002G000082P03LogDown = N3.frac (217063598507) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((217063598507 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-57814308437 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS002G000082P03LogDown - (1 : Rat)) = N3.frac (-57814308437) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((217063598507 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (491941505451 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS002G000082P03LogDown + (1 : Rat)) = N3.frac (491941505451) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-57814308437 : Int) * 274877906944 * (491941505451 : Int) = (-57814308437 : Int) * 274877906944 * (491941505451 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G000082P03LogDown - (1 : Rat)) / (q11EdgeS002G000082P03LogDown + (1 : Rat))) = N3.frac (-57814308437) (491941505451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G000082P03LogDown = ((q11EdgeS002G000082P03LogDown - (1 : Rat)) / (q11EdgeS002G000082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G000082P03LogDown = N3.frac (-57814308437) (491941505451) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hInt23 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-57814308437 : Int) * 491941505451 = (-57814308437 : Int) * 491941505451 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G000082P03LogDown = q11EdgeS002G000082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G000082P03LogH0 : Rat := ((107025098160398435209553451094172852923125608378984784007057827420270076120554265048131950804657047614744244134548840804 : Rat) / 106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795)
def q11EdgeS002G000082P03LogH1 : Rat := ((147960465836546967279865545258538632716161940347329865399269900518123464164047491232523588879161 : Rat) / 440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795)
def q11EdgeS002G000082P03LogH2 : Rat := ((367417515803511165592405802674740431633914258119038348460121544431671584 : Rat) / 1818947942015140573314873737792995306859480127771990565722990222221925795)
def q11EdgeS002G000082P03LogH3 : Rat := ((217079050447215065778600129586749595957431694765 : Rat) / 1503222729153454282233958744104150449358667994559)
def q11EdgeS002G000082P03LogH4 : Rat := ((99709382999251704233116 : Rat) / 887356964213119629949137)
def q11EdgeS002G000082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P03LogP1 : Rat := ((3342494260048569382969 : Rat) / 242006444785396262713401)
def q11EdgeS002G000082P03LogP2 : Rat := ((11172267878457633367573607500841989387254961 : Rat) / 58567119317667049957167223796265601923064986801)
def q11EdgeS002G000082P03LogP3 : Rat := ((37343241255469647341520319139128370382885909871529279848454159209 : Rat) / 14173620327390705766089925229555807585918026969651874538101222510820201)
def q11EdgeS002G000082P03LogP4 : Rat := ((124819569548016228029096592063590392522913582194443218235376020211864984681262819111521 : Rat) / 3430107465169848935353070026440415208803188129483150982881295433590642052359634659930304213601)
def q11EdgeS002G000082P03LogP5 : Rat := ((417208694755977446049509802371484466454014854736559084728965248590001517501498057390382814629428035769085849 : Rat) / 830108112877602580711719006272447111886335835733821028236449170694714252366675542911145182962112280758013915749167001)
def q11EdgeS002G000082P03LogP6 : Rat := ((1394517667464210282983545880819526394527807339367922233764734840943050398365906869196326552282110280302496961816420901051119505681 : Rat) / 200891513185023017305409194082740586528737833857704133904739589088824091992917324031387120818262903621079529854964021052581021708521749680401)
theorem q11EdgeS002G000082P03LogH6_exact : hsum (q11EdgeS002G000082P03LogY ^ 2) 6 0 = q11EdgeS002G000082P03LogH6 := by
  have hBridge1 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hInt2 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57814308437 : Int) * (-57814308437 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 491941505451 * 491941505451 := rfl
  have hBridge6 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03LogY ^ 2) = (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) := pow_two q11EdgeS002G000082P03LogY
  have hBridge8 : (q11EdgeS002G000082P03LogY ^ 2) = N3.frac (3342494260048569382969) (242006444785396262713401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G000082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G000082P03LogH5_exact : hsum (q11EdgeS002G000082P03LogY ^ 2) 5 1 = q11EdgeS002G000082P03LogH5 := by
  have hBridge1 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hInt2 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57814308437 : Int) * (-57814308437 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 491941505451 * 491941505451 := rfl
  have hBridge6 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03LogY ^ 2) = (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) := pow_two q11EdgeS002G000082P03LogY
  have hBridge8 : (q11EdgeS002G000082P03LogY ^ 2) = N3.frac (3342494260048569382969) (242006444785396262713401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3342494260048569382969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 242006444785396262713401 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH6)) = q11EdgeS002G000082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P03LogY ^ 2) 5 0 q11EdgeS002G000082P03LogH6 q11EdgeS002G000082P03LogH5 q11EdgeS002G000082P03LogH6_exact hBridge32
theorem q11EdgeS002G000082P03LogH4_exact : hsum (q11EdgeS002G000082P03LogY ^ 2) 4 2 = q11EdgeS002G000082P03LogH4 := by
  have hBridge1 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hInt2 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57814308437 : Int) * (-57814308437 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 491941505451 * 491941505451 := rfl
  have hBridge6 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03LogY ^ 2) = (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) := pow_two q11EdgeS002G000082P03LogY
  have hBridge8 : (q11EdgeS002G000082P03LogY ^ 2) = N3.frac (3342494260048569382969) (242006444785396262713401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P03LogH4 = N3.frac (99709382999251704233116) (887356964213119629949137) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2662070892639358889847411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3342494260048569382969 : Int) * (1 : Int) * (2662070892639358889847411 : Int) = (3342494260048569382969 : Int) * 242006444785396262713401 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH5) = N3.frac (3342494260048569382969) (2662070892639358889847411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2662070892639358889847411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (887356964213119629949137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2662070892639358889847411 + (3342494260048569382969 : Int) * 9) * (887356964213119629949137 : Int) = (99709382999251704233116 : Int) * 9 * 2662070892639358889847411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH5)) = N3.frac (99709382999251704233116) (887356964213119629949137) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (887356964213119629949137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (887356964213119629949137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99709382999251704233116 : Int) * 887356964213119629949137 = (99709382999251704233116 : Int) * 887356964213119629949137 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH5)) = q11EdgeS002G000082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P03LogY ^ 2) 4 1 q11EdgeS002G000082P03LogH5 q11EdgeS002G000082P03LogH4 q11EdgeS002G000082P03LogH5_exact hBridge32
theorem q11EdgeS002G000082P03LogH3_exact : hsum (q11EdgeS002G000082P03LogY ^ 2) 3 3 = q11EdgeS002G000082P03LogH3 := by
  have hBridge1 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hInt2 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57814308437 : Int) * (-57814308437 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 491941505451 * 491941505451 := rfl
  have hBridge6 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03LogY ^ 2) = (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) := pow_two q11EdgeS002G000082P03LogY
  have hBridge8 : (q11EdgeS002G000082P03LogY ^ 2) = N3.frac (3342494260048569382969) (242006444785396262713401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P03LogH3 = N3.frac (217079050447215065778600129586749595957431694765) (1503222729153454282233958744104150449358667994559) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P03LogH4 = N3.frac (99709382999251704233116) (887356964213119629949137) := rfl
  have hInt19 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (887356964213119629949137 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (214746104164779183176279820586307207051238284937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3342494260048569382969 : Int) * (99709382999251704233116 : Int) * (214746104164779183176279820586307207051238284937 : Int) = (333278040347983228902901285777484129456201404 : Int) * 242006444785396262713401 * 887356964213119629949137 := rfl
  have hBridge23 : ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH4) = N3.frac (333278040347983228902901285777484129456201404) (214746104164779183176279820586307207051238284937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (214746104164779183176279820586307207051238284937 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1503222729153454282233958744104150449358667994559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 214746104164779183176279820586307207051238284937 + (333278040347983228902901285777484129456201404 : Int) * 7) * (1503222729153454282233958744104150449358667994559 : Int) = (217079050447215065778600129586749595957431694765 : Int) * 7 * 214746104164779183176279820586307207051238284937 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH4)) = N3.frac (217079050447215065778600129586749595957431694765) (1503222729153454282233958744104150449358667994559) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1503222729153454282233958744104150449358667994559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1503222729153454282233958744104150449358667994559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (217079050447215065778600129586749595957431694765 : Int) * 1503222729153454282233958744104150449358667994559 = (217079050447215065778600129586749595957431694765 : Int) * 1503222729153454282233958744104150449358667994559 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH4)) = q11EdgeS002G000082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P03LogY ^ 2) 3 2 q11EdgeS002G000082P03LogH4 q11EdgeS002G000082P03LogH3 q11EdgeS002G000082P03LogH4_exact hBridge32
theorem q11EdgeS002G000082P03LogH2_exact : hsum (q11EdgeS002G000082P03LogY ^ 2) 2 4 = q11EdgeS002G000082P03LogH2 := by
  have hBridge1 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hInt2 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57814308437 : Int) * (-57814308437 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 491941505451 * 491941505451 := rfl
  have hBridge6 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03LogY ^ 2) = (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) := pow_two q11EdgeS002G000082P03LogY
  have hBridge8 : (q11EdgeS002G000082P03LogY ^ 2) = N3.frac (3342494260048569382969) (242006444785396262713401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P03LogH2 = N3.frac (367417515803511165592405802674740431633914258119038348460121544431671584) (1818947942015140573314873737792995306859480127771990565722990222221925795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P03LogH3 = N3.frac (217079050447215065778600129586749595957431694765) (1503222729153454282233958744104150449358667994559) := rfl
  have hInt19 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1503222729153454282233958744104150449358667994559 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (363789588403028114662974747558599061371896025554398113144598044444385159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3342494260048569382969 : Int) * (217079050447215065778600129586749595957431694765 : Int) * (363789588403028114662974747558599061371896025554398113144598044444385159 : Int) = (725585480096610185886211023228274052403646512928047063104699997457285 : Int) * 242006444785396262713401 * 1503222729153454282233958744104150449358667994559 := rfl
  have hBridge23 : ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH3) = N3.frac (725585480096610185886211023228274052403646512928047063104699997457285) (363789588403028114662974747558599061371896025554398113144598044444385159) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (363789588403028114662974747558599061371896025554398113144598044444385159 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1818947942015140573314873737792995306859480127771990565722990222221925795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 363789588403028114662974747558599061371896025554398113144598044444385159 + (725585480096610185886211023228274052403646512928047063104699997457285 : Int) * 5) * (1818947942015140573314873737792995306859480127771990565722990222221925795 : Int) = (367417515803511165592405802674740431633914258119038348460121544431671584 : Int) * 5 * 363789588403028114662974747558599061371896025554398113144598044444385159 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH3)) = N3.frac (367417515803511165592405802674740431633914258119038348460121544431671584) (1818947942015140573314873737792995306859480127771990565722990222221925795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1818947942015140573314873737792995306859480127771990565722990222221925795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1818947942015140573314873737792995306859480127771990565722990222221925795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (367417515803511165592405802674740431633914258119038348460121544431671584 : Int) * 1818947942015140573314873737792995306859480127771990565722990222221925795 = (367417515803511165592405802674740431633914258119038348460121544431671584 : Int) * 1818947942015140573314873737792995306859480127771990565722990222221925795 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH3)) = q11EdgeS002G000082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P03LogY ^ 2) 2 3 q11EdgeS002G000082P03LogH3 q11EdgeS002G000082P03LogH2 q11EdgeS002G000082P03LogH3_exact hBridge32
theorem q11EdgeS002G000082P03LogH1_exact : hsum (q11EdgeS002G000082P03LogY ^ 2) 1 5 = q11EdgeS002G000082P03LogH1 := by
  have hBridge1 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hInt2 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57814308437 : Int) * (-57814308437 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 491941505451 * 491941505451 := rfl
  have hBridge6 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03LogY ^ 2) = (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) := pow_two q11EdgeS002G000082P03LogY
  have hBridge8 : (q11EdgeS002G000082P03LogY ^ 2) = N3.frac (3342494260048569382969) (242006444785396262713401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P03LogH1 = N3.frac (147960465836546967279865545258538632716161940347329865399269900518123464164047491232523588879161) (440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P03LogH2 = N3.frac (367417515803511165592405802674740431633914258119038348460121544431671584) (1818947942015140573314873737792995306859480127771990565722990222221925795) := rfl
  have hInt19 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1818947942015140573314873737792995306859480127771990565722990222221925795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3342494260048569382969 : Int) * (367417515803511165592405802674740431633914258119038348460121544431671584 : Int) * (440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795 : Int) = (1228090937614540600873105238587537672914448141661740020458929192301554146440897446616130852896 : Int) * 242006444785396262713401 * 1818947942015140573314873737792995306859480127771990565722990222221925795 := rfl
  have hBridge23 : ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH2) = N3.frac (1228090937614540600873105238587537672914448141661740020458929192301554146440897446616130852896) (440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795 + (1228090937614540600873105238587537672914448141661740020458929192301554146440897446616130852896 : Int) * 3) * (440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795 : Int) = (147960465836546967279865545258538632716161940347329865399269900518123464164047491232523588879161 : Int) * 3 * 440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH2)) = N3.frac (147960465836546967279865545258538632716161940347329865399269900518123464164047491232523588879161) (440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (147960465836546967279865545258538632716161940347329865399269900518123464164047491232523588879161 : Int) * 440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795 = (147960465836546967279865545258538632716161940347329865399269900518123464164047491232523588879161 : Int) * 440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH2)) = q11EdgeS002G000082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P03LogY ^ 2) 1 4 q11EdgeS002G000082P03LogH2 q11EdgeS002G000082P03LogH1 q11EdgeS002G000082P03LogH2_exact hBridge32
theorem q11EdgeS002G000082P03LogH0_exact : hsum (q11EdgeS002G000082P03LogY ^ 2) 0 6 = q11EdgeS002G000082P03LogH0 := by
  have hBridge1 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hInt2 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-57814308437 : Int) * (-57814308437 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 491941505451 * 491941505451 := rfl
  have hBridge6 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03LogY ^ 2) = (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) := pow_two q11EdgeS002G000082P03LogY
  have hBridge8 : (q11EdgeS002G000082P03LogY ^ 2) = N3.frac (3342494260048569382969) (242006444785396262713401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G000082P03LogH0 = N3.frac (107025098160398435209553451094172852923125608378984784007057827420270076120554265048131950804657047614744244134548840804) (106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G000082P03LogH1 = N3.frac (147960465836546967279865545258538632716161940347329865399269900518123464164047491232523588879161) (440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795) := rfl
  have hInt19 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3342494260048569382969 : Int) * (147960465836546967279865545258538632716161940347329865399269900518123464164047491232523588879161 : Int) * (106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795 : Int) = (494557007772770684882845289208806897712509459811085383380183847781747066830903707868318991185971584132458280072409009 : Int) * 242006444785396262713401 * 440197124696797280036977320059853285129742476617004376136432913977465730052819781357722374078795 := rfl
  have hBridge23 : ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH1) = N3.frac (494557007772770684882845289208806897712509459811085383380183847781747066830903707868318991185971584132458280072409009) (106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795 + (494557007772770684882845289208806897712509459811085383380183847781747066830903707868318991185971584132458280072409009 : Int) * 1) * (106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795 : Int) = (107025098160398435209553451094172852923125608378984784007057827420270076120554265048131950804657047614744244134548840804 : Int) * 1 * 106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH1)) = N3.frac (107025098160398435209553451094172852923125608378984784007057827420270076120554265048131950804657047614744244134548840804) (106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (107025098160398435209553451094172852923125608378984784007057827420270076120554265048131950804657047614744244134548840804 : Int) * 106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795 = (107025098160398435209553451094172852923125608378984784007057827420270076120554265048131950804657047614744244134548840804 : Int) * 106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G000082P03LogY ^ 2) * q11EdgeS002G000082P03LogH1)) = q11EdgeS002G000082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G000082P03LogY ^ 2) 0 5 q11EdgeS002G000082P03LogH1 q11EdgeS002G000082P03LogH0 q11EdgeS002G000082P03LogH1_exact hBridge32
theorem q11EdgeS002G000082P03LogP0_exact : (q11EdgeS002G000082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P03LogP0 := by
  have hBridge1 : q11EdgeS002G000082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G000082P03LogP1_exact : (q11EdgeS002G000082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P03LogP1 := by
  have hBridge1 : q11EdgeS002G000082P03LogP1 = N3.frac (3342494260048569382969) (242006444785396262713401) := rfl
  have hBridge2 : q11EdgeS002G000082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hInt4 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57814308437 : Int) * (-57814308437 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 491941505451 * 491941505451 := rfl
  have hBridge8 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P03LogY ^ 2) = (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) := pow_two q11EdgeS002G000082P03LogY
  have hBridge10 : (q11EdgeS002G000082P03LogY ^ 2) = N3.frac (3342494260048569382969) (242006444785396262713401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3342494260048569382969 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 1 * 242006444785396262713401 := rfl
  have hBridge15 : (q11EdgeS002G000082P03LogP0 * (q11EdgeS002G000082P03LogY ^ 2)) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3342494260048569382969 : Int) * 242006444785396262713401 = (3342494260048569382969 : Int) * 242006444785396262713401 := rfl
  have hBridge19 : (q11EdgeS002G000082P03LogP0 * (q11EdgeS002G000082P03LogY ^ 2)) = q11EdgeS002G000082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P03LogY ^ 2) 0 q11EdgeS002G000082P03LogP0 q11EdgeS002G000082P03LogP1 q11EdgeS002G000082P03LogP0_exact hBridge19
theorem q11EdgeS002G000082P03LogP2_exact : (q11EdgeS002G000082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P03LogP2 := by
  have hBridge1 : q11EdgeS002G000082P03LogP2 = N3.frac (11172267878457633367573607500841989387254961) (58567119317667049957167223796265601923064986801) := rfl
  have hBridge2 : q11EdgeS002G000082P03LogP1 = N3.frac (3342494260048569382969) (242006444785396262713401) := rfl
  have hBridge3 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hInt4 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57814308437 : Int) * (-57814308437 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 491941505451 * 491941505451 := rfl
  have hBridge8 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P03LogY ^ 2) = (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) := pow_two q11EdgeS002G000082P03LogY
  have hBridge10 : (q11EdgeS002G000082P03LogY ^ 2) = N3.frac (3342494260048569382969) (242006444785396262713401) := hBridge9.trans hBridge8
  have hInt11 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (58567119317667049957167223796265601923064986801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3342494260048569382969 : Int) * (3342494260048569382969 : Int) * (58567119317667049957167223796265601923064986801 : Int) = (11172267878457633367573607500841989387254961 : Int) * 242006444785396262713401 * 242006444785396262713401 := rfl
  have hBridge15 : (q11EdgeS002G000082P03LogP1 * (q11EdgeS002G000082P03LogY ^ 2)) = N3.frac (11172267878457633367573607500841989387254961) (58567119317667049957167223796265601923064986801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (58567119317667049957167223796265601923064986801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (58567119317667049957167223796265601923064986801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11172267878457633367573607500841989387254961 : Int) * 58567119317667049957167223796265601923064986801 = (11172267878457633367573607500841989387254961 : Int) * 58567119317667049957167223796265601923064986801 := rfl
  have hBridge19 : (q11EdgeS002G000082P03LogP1 * (q11EdgeS002G000082P03LogY ^ 2)) = q11EdgeS002G000082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P03LogY ^ 2) 1 q11EdgeS002G000082P03LogP1 q11EdgeS002G000082P03LogP2 q11EdgeS002G000082P03LogP1_exact hBridge19
theorem q11EdgeS002G000082P03LogP3_exact : (q11EdgeS002G000082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P03LogP3 := by
  have hBridge1 : q11EdgeS002G000082P03LogP3 = N3.frac (37343241255469647341520319139128370382885909871529279848454159209) (14173620327390705766089925229555807585918026969651874538101222510820201) := rfl
  have hBridge2 : q11EdgeS002G000082P03LogP2 = N3.frac (11172267878457633367573607500841989387254961) (58567119317667049957167223796265601923064986801) := rfl
  have hBridge3 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hInt4 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57814308437 : Int) * (-57814308437 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 491941505451 * 491941505451 := rfl
  have hBridge8 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P03LogY ^ 2) = (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) := pow_two q11EdgeS002G000082P03LogY
  have hBridge10 : (q11EdgeS002G000082P03LogY ^ 2) = N3.frac (3342494260048569382969) (242006444785396262713401) := hBridge9.trans hBridge8
  have hInt11 : (58567119317667049957167223796265601923064986801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14173620327390705766089925229555807585918026969651874538101222510820201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11172267878457633367573607500841989387254961 : Int) * (3342494260048569382969 : Int) * (14173620327390705766089925229555807585918026969651874538101222510820201 : Int) = (37343241255469647341520319139128370382885909871529279848454159209 : Int) * 58567119317667049957167223796265601923064986801 * 242006444785396262713401 := rfl
  have hBridge15 : (q11EdgeS002G000082P03LogP2 * (q11EdgeS002G000082P03LogY ^ 2)) = N3.frac (37343241255469647341520319139128370382885909871529279848454159209) (14173620327390705766089925229555807585918026969651874538101222510820201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14173620327390705766089925229555807585918026969651874538101222510820201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14173620327390705766089925229555807585918026969651874538101222510820201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37343241255469647341520319139128370382885909871529279848454159209 : Int) * 14173620327390705766089925229555807585918026969651874538101222510820201 = (37343241255469647341520319139128370382885909871529279848454159209 : Int) * 14173620327390705766089925229555807585918026969651874538101222510820201 := rfl
  have hBridge19 : (q11EdgeS002G000082P03LogP2 * (q11EdgeS002G000082P03LogY ^ 2)) = q11EdgeS002G000082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P03LogY ^ 2) 2 q11EdgeS002G000082P03LogP2 q11EdgeS002G000082P03LogP3 q11EdgeS002G000082P03LogP2_exact hBridge19
theorem q11EdgeS002G000082P03LogP4_exact : (q11EdgeS002G000082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P03LogP4 := by
  have hBridge1 : q11EdgeS002G000082P03LogP4 = N3.frac (124819569548016228029096592063590392522913582194443218235376020211864984681262819111521) (3430107465169848935353070026440415208803188129483150982881295433590642052359634659930304213601) := rfl
  have hBridge2 : q11EdgeS002G000082P03LogP3 = N3.frac (37343241255469647341520319139128370382885909871529279848454159209) (14173620327390705766089925229555807585918026969651874538101222510820201) := rfl
  have hBridge3 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hInt4 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57814308437 : Int) * (-57814308437 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 491941505451 * 491941505451 := rfl
  have hBridge8 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P03LogY ^ 2) = (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) := pow_two q11EdgeS002G000082P03LogY
  have hBridge10 : (q11EdgeS002G000082P03LogY ^ 2) = N3.frac (3342494260048569382969) (242006444785396262713401) := hBridge9.trans hBridge8
  have hInt11 : (14173620327390705766089925229555807585918026969651874538101222510820201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3430107465169848935353070026440415208803188129483150982881295433590642052359634659930304213601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37343241255469647341520319139128370382885909871529279848454159209 : Int) * (3342494260048569382969 : Int) * (3430107465169848935353070026440415208803188129483150982881295433590642052359634659930304213601 : Int) = (124819569548016228029096592063590392522913582194443218235376020211864984681262819111521 : Int) * 14173620327390705766089925229555807585918026969651874538101222510820201 * 242006444785396262713401 := rfl
  have hBridge15 : (q11EdgeS002G000082P03LogP3 * (q11EdgeS002G000082P03LogY ^ 2)) = N3.frac (124819569548016228029096592063590392522913582194443218235376020211864984681262819111521) (3430107465169848935353070026440415208803188129483150982881295433590642052359634659930304213601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3430107465169848935353070026440415208803188129483150982881295433590642052359634659930304213601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3430107465169848935353070026440415208803188129483150982881295433590642052359634659930304213601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124819569548016228029096592063590392522913582194443218235376020211864984681262819111521 : Int) * 3430107465169848935353070026440415208803188129483150982881295433590642052359634659930304213601 = (124819569548016228029096592063590392522913582194443218235376020211864984681262819111521 : Int) * 3430107465169848935353070026440415208803188129483150982881295433590642052359634659930304213601 := rfl
  have hBridge19 : (q11EdgeS002G000082P03LogP3 * (q11EdgeS002G000082P03LogY ^ 2)) = q11EdgeS002G000082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P03LogY ^ 2) 3 q11EdgeS002G000082P03LogP3 q11EdgeS002G000082P03LogP4 q11EdgeS002G000082P03LogP3_exact hBridge19
theorem q11EdgeS002G000082P03LogP5_exact : (q11EdgeS002G000082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P03LogP5 := by
  have hBridge1 : q11EdgeS002G000082P03LogP5 = N3.frac (417208694755977446049509802371484466454014854736559084728965248590001517501498057390382814629428035769085849) (830108112877602580711719006272447111886335835733821028236449170694714252366675542911145182962112280758013915749167001) := rfl
  have hBridge2 : q11EdgeS002G000082P03LogP4 = N3.frac (124819569548016228029096592063590392522913582194443218235376020211864984681262819111521) (3430107465169848935353070026440415208803188129483150982881295433590642052359634659930304213601) := rfl
  have hBridge3 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hInt4 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57814308437 : Int) * (-57814308437 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 491941505451 * 491941505451 := rfl
  have hBridge8 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P03LogY ^ 2) = (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) := pow_two q11EdgeS002G000082P03LogY
  have hBridge10 : (q11EdgeS002G000082P03LogY ^ 2) = N3.frac (3342494260048569382969) (242006444785396262713401) := hBridge9.trans hBridge8
  have hInt11 : (3430107465169848935353070026440415208803188129483150982881295433590642052359634659930304213601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (830108112877602580711719006272447111886335835733821028236449170694714252366675542911145182962112280758013915749167001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124819569548016228029096592063590392522913582194443218235376020211864984681262819111521 : Int) * (3342494260048569382969 : Int) * (830108112877602580711719006272447111886335835733821028236449170694714252366675542911145182962112280758013915749167001 : Int) = (417208694755977446049509802371484466454014854736559084728965248590001517501498057390382814629428035769085849 : Int) * 3430107465169848935353070026440415208803188129483150982881295433590642052359634659930304213601 * 242006444785396262713401 := rfl
  have hBridge15 : (q11EdgeS002G000082P03LogP4 * (q11EdgeS002G000082P03LogY ^ 2)) = N3.frac (417208694755977446049509802371484466454014854736559084728965248590001517501498057390382814629428035769085849) (830108112877602580711719006272447111886335835733821028236449170694714252366675542911145182962112280758013915749167001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (830108112877602580711719006272447111886335835733821028236449170694714252366675542911145182962112280758013915749167001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (830108112877602580711719006272447111886335835733821028236449170694714252366675542911145182962112280758013915749167001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (417208694755977446049509802371484466454014854736559084728965248590001517501498057390382814629428035769085849 : Int) * 830108112877602580711719006272447111886335835733821028236449170694714252366675542911145182962112280758013915749167001 = (417208694755977446049509802371484466454014854736559084728965248590001517501498057390382814629428035769085849 : Int) * 830108112877602580711719006272447111886335835733821028236449170694714252366675542911145182962112280758013915749167001 := rfl
  have hBridge19 : (q11EdgeS002G000082P03LogP4 * (q11EdgeS002G000082P03LogY ^ 2)) = q11EdgeS002G000082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P03LogY ^ 2) 4 q11EdgeS002G000082P03LogP4 q11EdgeS002G000082P03LogP5 q11EdgeS002G000082P03LogP4_exact hBridge19
theorem q11EdgeS002G000082P03LogP6_exact : (q11EdgeS002G000082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P03LogP6 := by
  have hBridge1 : q11EdgeS002G000082P03LogP6 = N3.frac (1394517667464210282983545880819526394527807339367922233764734840943050398365906869196326552282110280302496961816420901051119505681) (200891513185023017305409194082740586528737833857704133904739589088824091992917324031387120818262903621079529854964021052581021708521749680401) := rfl
  have hBridge2 : q11EdgeS002G000082P03LogP5 = N3.frac (417208694755977446049509802371484466454014854736559084728965248590001517501498057390382814629428035769085849) (830108112877602580711719006272447111886335835733821028236449170694714252366675542911145182962112280758013915749167001) := rfl
  have hBridge3 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hInt4 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-57814308437 : Int) * (-57814308437 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 491941505451 * 491941505451 := rfl
  have hBridge8 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P03LogY ^ 2) = (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) := pow_two q11EdgeS002G000082P03LogY
  have hBridge10 : (q11EdgeS002G000082P03LogY ^ 2) = N3.frac (3342494260048569382969) (242006444785396262713401) := hBridge9.trans hBridge8
  have hInt11 : (830108112877602580711719006272447111886335835733821028236449170694714252366675542911145182962112280758013915749167001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (200891513185023017305409194082740586528737833857704133904739589088824091992917324031387120818262903621079529854964021052581021708521749680401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (417208694755977446049509802371484466454014854736559084728965248590001517501498057390382814629428035769085849 : Int) * (3342494260048569382969 : Int) * (200891513185023017305409194082740586528737833857704133904739589088824091992917324031387120818262903621079529854964021052581021708521749680401 : Int) = (1394517667464210282983545880819526394527807339367922233764734840943050398365906869196326552282110280302496961816420901051119505681 : Int) * 830108112877602580711719006272447111886335835733821028236449170694714252366675542911145182962112280758013915749167001 * 242006444785396262713401 := rfl
  have hBridge15 : (q11EdgeS002G000082P03LogP5 * (q11EdgeS002G000082P03LogY ^ 2)) = N3.frac (1394517667464210282983545880819526394527807339367922233764734840943050398365906869196326552282110280302496961816420901051119505681) (200891513185023017305409194082740586528737833857704133904739589088824091992917324031387120818262903621079529854964021052581021708521749680401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (200891513185023017305409194082740586528737833857704133904739589088824091992917324031387120818262903621079529854964021052581021708521749680401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (200891513185023017305409194082740586528737833857704133904739589088824091992917324031387120818262903621079529854964021052581021708521749680401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1394517667464210282983545880819526394527807339367922233764734840943050398365906869196326552282110280302496961816420901051119505681 : Int) * 200891513185023017305409194082740586528737833857704133904739589088824091992917324031387120818262903621079529854964021052581021708521749680401 = (1394517667464210282983545880819526394527807339367922233764734840943050398365906869196326552282110280302496961816420901051119505681 : Int) * 200891513185023017305409194082740586528737833857704133904739589088824091992917324031387120818262903621079529854964021052581021708521749680401 := rfl
  have hBridge19 : (q11EdgeS002G000082P03LogP5 * (q11EdgeS002G000082P03LogY ^ 2)) = q11EdgeS002G000082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P03LogY ^ 2) 5 q11EdgeS002G000082P03LogP5 q11EdgeS002G000082P03LogP6 q11EdgeS002G000082P03LogP5_exact hBridge19
def q11EdgeS002G000082P03LogPositive : QI := ⟨((1264611795783 : Rat) / 1099511627776), ((1264611795789 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082P03LogPositive_exact : logPos q11EdgeS002G000082P03LogArgument q11EdgeS002G000082P03LogK = q11EdgeS002G000082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G000082P03LogArgument q11EdgeS002G000082P03LogK q11EdgeS002G000082P03LogDown q11EdgeS002G000082P03LogUp q11EdgeS002G000082P03LogY q11EdgeS002G000082P03LogH0 q11EdgeS002G000082P03LogP6 q11EdgeS002G000082P03LogPositive
    q11EdgeS002G000082P03LogDown_exact q11EdgeS002G000082P03LogUp_exact q11EdgeS002G000082P03LogY_exact q11EdgeS002G000082P03LogH0_exact q11EdgeS002G000082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P03LogDown = N3.frac (217063598507) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G000082P03LogUp = N3.frac (868254394029) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G000082P03LogY = N3.frac (-57814308437) (491941505451) := rfl
  have hBridge7 : q11EdgeS002G000082P03LogH0 = N3.frac (107025098160398435209553451094172852923125608378984784007057827420270076120554265048131950804657047614744244134548840804) (106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795) := rfl
  have hBridge8 : q11EdgeS002G000082P03LogP6 = N3.frac (1394517667464210282983545880819526394527807339367922233764734840943050398365906869196326552282110280302496961816420901051119505681) (200891513185023017305409194082740586528737833857704133904739589088824091992917324031387120818262903621079529854964021052581021708521749680401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (217063598507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 217063598506 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G000082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (491941505451 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 491941505450 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-57814308437 : Int) * 1 < (0 : Int) * 491941505451 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57814308436 rfl
  have hBridge16 : q11EdgeS002G000082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS002G000082P03LogY) = N3.frac (57814308437) (491941505451) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-57814308437) (491941505451))
  have hInt18 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52406794791132378167725742149582192490669772886473490269895746693182102440816132634617344095543738364344043293794762264631022214545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-57814308437 : Int) * (107025098160398435209553451094172852923125608378984784007057827420270076120554265048131950804657047614744244134548840804 : Int) * (52406794791132378167725742149582192490669772886473490269895746693182102440816132634617344095543738364344043293794762264631022214545 : Int) = (-6187582035545476432017283950596304452289820972915897891513866019370610206675192674888549254494952886804618879265234810083267063348 : Int) * 491941505451 * 106530541152625664524670605804964046025413098919173698623677643572488329053723361340263631813471076030611785854476431795 := rfl
  have hBridge22 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogH0) = N3.frac (-6187582035545476432017283950596304452289820972915897891513866019370610206675192674888549254494952886804618879265234810083267063348) (52406794791132378167725742149582192490669772886473490269895746693182102440816132634617344095543738364344043293794762264631022214545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (52406794791132378167725742149582192490669772886473490269895746693182102440816132634617344095543738364344043293794762264631022214545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52406794791132378167725742149582192490669772886473490269895746693182102440816132634617344095543738364344043293794762264631022214545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6187582035545476432017283950596304452289820972915897891513866019370610206675192674888549254494952886804618879265234810083267063348 : Int) * (52406794791132378167725742149582192490669772886473490269895746693182102440816132634617344095543738364344043293794762264631022214545 : Int) = (-12375164071090952864034567901192608904579641945831795783027732038741220413350385349777098508989905773609237758530469620166534126696 : Int) * 1 * 52406794791132378167725742149582192490669772886473490269895746693182102440816132634617344095543738364344043293794762264631022214545 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogH0)) = N3.frac (-12375164071090952864034567901192608904579641945831795783027732038741220413350385349777098508989905773609237758530469620166534126696) (52406794791132378167725742149582192490669772886473490269895746693182102440816132634617344095543738364344043293794762264631022214545) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (200891513185023017305409194082740586528737833857704133904739589088824091992917324031387120818262903621079529854964021052581021708521749680401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (98826873428569639039309424382640045192846020262859690547643684480475257174313863213378960591108675782060383174650300202047165448441901653553046049365851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57814308437 : Int) * (1394517667464210282983545880819526394527807339367922233764734840943050398365906869196326552282110280302496961816420901051119505681 : Int) * (98826873428569639039309424382640045192846020262859690547643684480475257174313863213378960591108675782060383174650300202047165448441901653553046049365851 : Int) = (80623074547621652959037774149640941305493202491529388646704395787801651682762260520933437601010729982657085011709969744782880605588307730597 : Int) * 491941505451 * 200891513185023017305409194082740586528737833857704133904739589088824091992917324031387120818262903621079529854964021052581021708521749680401 := rfl
  have hBridge32 : ((-q11EdgeS002G000082P03LogY) * q11EdgeS002G000082P03LogP6) = N3.frac (80623074547621652959037774149640941305493202491529388646704395787801651682762260520933437601010729982657085011709969744782880605588307730597) (98826873428569639039309424382640045192846020262859690547643684480475257174313863213378960591108675782060383174650300202047165448441901653553046049365851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (491941505451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-57814308437 : Int) * (-57814308437 : Int) * (242006444785396262713401 : Int) = (3342494260048569382969 : Int) * 491941505451 * 491941505451 := rfl
  have hBridge37 : (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) = N3.frac (3342494260048569382969) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS002G000082P03LogY ^ 2) = (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogY) := pow_two q11EdgeS002G000082P03LogY
  have hBridge39 : (q11EdgeS002G000082P03LogY ^ 2) = N3.frac (3342494260048569382969) (242006444785396262713401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 242006444785396262713401 - (3342494260048569382969 : Int) * 1) * (242006444785396262713401 : Int) = (238663950525347693330432 : Int) * 1 * 242006444785396262713401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS002G000082P03LogY ^ 2)) = N3.frac (238663950525347693330432) (242006444785396262713401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (98826873428569639039309424382640045192846020262859690547643684480475257174313863213378960591108675782060383174650300202047165448441901653553046049365851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (242006444785396262713401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (97461916980957406011162715967863765614525228401413223360413078498949336497150185629576531461197163581068893293120885267131809395768397823528764107128832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (238663950525347693330432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (80623074547621652959037774149640941305493202491529388646704395787801651682762260520933437601010729982657085011709969744782880605588307730597 : Int) * 242006444785396262713401 * (97461916980957406011162715967863765614525228401413223360413078498949336497150185629576531461197163581068893293120885267131809395768397823528764107128832 : Int) = (80623074547621652959037774149640941305493202491529388646704395787801651682762260520933437601010729982657085011709969744782880605588307730597 : Int) * 98826873428569639039309424382640045192846020262859690547643684480475257174313863213378960591108675782060383174650300202047165448441901653553046049365851 * (238663950525347693330432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS002G000082P03LogY) * q11EdgeS002G000082P03LogP6) / ((1 : Rat) - (q11EdgeS002G000082P03LogY ^ 2))) = N3.frac (80623074547621652959037774149640941305493202491529388646704395787801651682762260520933437601010729982657085011709969744782880605588307730597) (97461916980957406011162715967863765614525228401413223360413078498949336497150185629576531461197163581068893293120885267131809395768397823528764107128832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (97461916980957406011162715967863765614525228401413223360413078498949336497150185629576531461197163581068893293120885267131809395768397823528764107128832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (48730958490478703005581357983931882807262614200706611680206539249474668248575092814788265730598581790534446646560442633565904697884198911764382053564416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (80623074547621652959037774149640941305493202491529388646704395787801651682762260520933437601010729982657085011709969744782880605588307730597 : Int) * (48730958490478703005581357983931882807262614200706611680206539249474668248575092814788265730598581790534446646560442633565904697884198911764382053564416 : Int) = (80623074547621652959037774149640941305493202491529388646704395787801651682762260520933437601010729982657085011709969744782880605588307730597 : Int) * 1 * 97461916980957406011162715967863765614525228401413223360413078498949336497150185629576531461197163581068893293120885267131809395768397823528764107128832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS002G000082P03LogY) * q11EdgeS002G000082P03LogP6) / ((1 : Rat) - (q11EdgeS002G000082P03LogY ^ 2)))) = N3.frac (80623074547621652959037774149640941305493202491529388646704395787801651682762260520933437601010729982657085011709969744782880605588307730597) (48730958490478703005581357983931882807262614200706611680206539249474668248575092814788265730598581790534446646560442633565904697884198911764382053564416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS002G000082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G000082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS002G000082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS002G000082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((868254394029 : Int) * 274877906944 - (217063598507 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS002G000082P03LogUp - q11EdgeS002G000082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (868254394028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (217063598507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (868254394028 : Int) = (1 : Int) * 1099511627776 * (217063598507 : Int) := rfl
  have hBridge77 : ((q11EdgeS002G000082P03LogUp - q11EdgeS002G000082P03LogDown) / q11EdgeS002G000082P03LogDown) = N3.frac (1) (868254394028) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (52406794791132378167725742149582192490669772886473490269895746693182102440816132634617344095543738364344043293794762264631022214545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (48730958490478703005581357983931882807262614200706611680206539249474668248575092814788265730598581790534446646560442633565904697884198911764382053564416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2680202716976328665306974689116253554399443781038863642411359658721106753671630104813354615182921998479394565560824344846124758383630940147041012946042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12375164071090952864034567901192608904579641945831795783027732038741220413350385349777098508989905773609237758530469620166534126696 : Int) * 48730958490478703005581357983931882807262614200706611680206539249474668248575092814788265730598581790534446646560442633565904697884198911764382053564416 - (80623074547621652959037774149640941305493202491529388646704395787801651682762260520933437601010729982657085011709969744782880605588307730597 : Int) * 52406794791132378167725742149582192490669772886473490269895746693182102440816132634617344095543738364344043293794762264631022214545) * (2680202716976328665306974689116253554399443781038863642411359658721106753671630104813354615182921998479394565560824344846124758383630940147041012946042880 : Int) = (-632894045491415308913170592299789879267703783295434396223655534092719931216145238581852832361201207615166892916669130980286683052009399718246253399556979 : Int) * 52406794791132378167725742149582192490669772886473490269895746693182102440816132634617344095543738364344043293794762264631022214545 * 48730958490478703005581357983931882807262614200706611680206539249474668248575092814788265730598581790534446646560442633565904697884198911764382053564416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P03LogY) * q11EdgeS002G000082P03LogP6) / ((1 : Rat) - (q11EdgeS002G000082P03LogY ^ 2))))) = N3.frac (-632894045491415308913170592299789879267703783295434396223655534092719931216145238581852832361201207615166892916669130980286683052009399718246253399556979) (2680202716976328665306974689116253554399443781038863642411359658721106753671630104813354615182921998479394565560824344846124758383630940147041012946042880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS002G000082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2680202716976328665306974689116253554399443781038863642411359658721106753671630104813354615182921998479394565560824344846124758383630940147041012946042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (255604049394257418184945553695321422042793634513746608964096036789045977942622194749198400038044166419925171428759035572636104429591268553451634688000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-632894045491415308913170592299789879267703783295434396223655534092719931216145238581852832361201207615166892916669130980286683052009399718246253399556979 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 2680202716976328665306974689116253554399443781038863642411359658721106753671630104813354615182921998479394565560824344846124758383630940147041012946042880) * (255604049394257418184945553695321422042793634513746608964096036789045977942622194749198400038044166419925171428759035572636104429591268553451634688000000000000000000000 : Int) = (293984972735507893812504287167055793637940814504610289691283699095542529158903899680500809007246581007141000606574352479377679554794327078066583316170523147991081841917 : Int) * 2680202716976328665306974689116253554399443781038863642411359658721106753671630104813354615182921998479394565560824344846124758383630940147041012946042880 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P03LogY) * q11EdgeS002G000082P03LogP6) / ((1 : Rat) - (q11EdgeS002G000082P03LogY ^ 2))))) + ((q11EdgeS002G000082P03LogK : Rat) * L2.lo)) = N3.frac (293984972735507893812504287167055793637940814504610289691283699095542529158903899680500809007246581007141000606574352479377679554794327078066583316170523147991081841917) (255604049394257418184945553695321422042793634513746608964096036789045977942622194749198400038044166419925171428759035572636104429591268553451634688000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (52406794791132378167725742149582192490669772886473490269895746693182102440816132634617344095543738364344043293794762264631022214545 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (48730958490478703005581357983931882807262614200706611680206539249474668248575092814788265730598581790534446646560442633565904697884198911764382053564416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (2680202716976328665306974689116253554399443781038863642411359658721106753671630104813354615182921998479394565560824344846124758383630940147041012946042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12375164071090952864034567901192608904579641945831795783027732038741220413350385349777098508989905773609237758530469620166534126696 : Int) * 48730958490478703005581357983931882807262614200706611680206539249474668248575092814788265730598581790534446646560442633565904697884198911764382053564416 + (80623074547621652959037774149640941305493202491529388646704395787801651682762260520933437601010729982657085011709969744782880605588307730597 : Int) * 52406794791132378167725742149582192490669772886473490269895746693182102440816132634617344095543738364344043293794762264631022214545) * (2680202716976328665306974689116253554399443781038863642411359658721106753671630104813354615182921998479394565560824344846124758383630940147041012946042880 : Int) = (-632894045482546770712932210474295724111243279751830143949587301341582447679487056896748983703898529479055712618576851628998586380083282851631539549191309 : Int) * 52406794791132378167725742149582192490669772886473490269895746693182102440816132634617344095543738364344043293794762264631022214545 * 48730958490478703005581357983931882807262614200706611680206539249474668248575092814788265730598581790534446646560442633565904697884198911764382053564416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P03LogY) * q11EdgeS002G000082P03LogP6) / ((1 : Rat) - (q11EdgeS002G000082P03LogY ^ 2))))) = N3.frac (-632894045482546770712932210474295724111243279751830143949587301341582447679487056896748983703898529479055712618576851628998586380083282851631539549191309) (2680202716976328665306974689116253554399443781038863642411359658721106753671630104813354615182921998479394565560824344846124758383630940147041012946042880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (2680202716976328665306974689116253554399443781038863642411359658721106753671630104813354615182921998479394565560824344846124758383630940147041012946042880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (868254394028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (382886102425189809329567812730893364914206254434123377487337094103015250524518586401907802168988856925627795080117763549446394054804420021005858992291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-632894045482546770712932210474295724111243279751830143949587301341582447679487056896748983703898529479055712618576851628998586380083282851631539549191309 : Int) * 868254394028 + (1 : Int) * 2680202716976328665306974689116253554399443781038863642411359658721106753671630104813354615182921998479394565560824344846124758383630940147041012946042880) * (382886102425189809329567812730893364914206254434123377487337094103015250524518586401907802168988856925627795080117763549446394054804420021005858992291840 : Int) = (-90413435068494269181587350789316525879931503461406454602398542814060820306127439587067009952380841725681123244719263150057580995693167484106996548456907 : Int) * 2680202716976328665306974689116253554399443781038863642411359658721106753671630104813354615182921998479394565560824344846124758383630940147041012946042880 * 868254394028 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P03LogY) * q11EdgeS002G000082P03LogP6) / ((1 : Rat) - (q11EdgeS002G000082P03LogY ^ 2))))) + ((q11EdgeS002G000082P03LogUp - q11EdgeS002G000082P03LogDown) / q11EdgeS002G000082P03LogDown)) = N3.frac (-90413435068494269181587350789316525879931503461406454602398542814060820306127439587067009952380841725681123244719263150057580995693167484106996548456907) (382886102425189809329567812730893364914206254434123377487337094103015250524518586401907802168988856925627795080117763549446394054804420021005858992291840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS002G000082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (382886102425189809329567812730893364914206254434123377487337094103015250524518586401907802168988856925627795080117763549446394054804420021005858992291840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (36514864199179631169277936242188774577541947787678086994870862398435139706088884964171200005434880917132167346965576510376586347084466936207376384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-90413435068494269181587350789316525879931503461406454602398542814060820306127439587067009952380841725681123244719263150057580995693167484106996548456907 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 382886102425189809329567812730893364914206254434123377487337094103015250524518586401907802168988856925627795080117763549446394054804420021005858992291840) * (36514864199179631169277936242188774577541947787678086994870862398435139706088884964171200005434880917132167346965576510376586347084466936207376384000000000000000000000 : Int) = (41997853248092578850757387657347458623283542681335505245058054005547223049045890207340160632238449164887354141703921933596497976872022344334425023630607014854608922149 : Int) * 382886102425189809329567812730893364914206254434123377487337094103015250524518586401907802168988856925627795080117763549446394054804420021005858992291840 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P03LogY) * q11EdgeS002G000082P03LogP6) / ((1 : Rat) - (q11EdgeS002G000082P03LogY ^ 2))))) + ((q11EdgeS002G000082P03LogUp - q11EdgeS002G000082P03LogDown) / q11EdgeS002G000082P03LogDown)) + ((q11EdgeS002G000082P03LogK : Rat) * L2.hi)) = N3.frac (41997853248092578850757387657347458623283542681335505245058054005547223049045890207340160632238449164887354141703921933596497976872022344334425023630607014854608922149) (36514864199179631169277936242188774577541947787678086994870862398435139706088884964171200005434880917132167346965576510376586347084466936207376384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (255604049394257418184945553695321422042793634513746608964096036789045977942622194749198400038044166419925171428759035572636104429591268553451634688000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1264611795783 : Int) * 255604049394257418184945553695321422042793634513746608964096036789045977942622194749198400038044166419925171428759035572636104429591268553451634688000000000000000000000 ≤ (293984972735507893812504287167055793637940814504610289691283699095542529158903899680500809007246581007141000606574352479377679554794327078066583316170523147991081841917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 222756861250750251306388129337351332200863513470078056485877871969509463965108866581122047603369943876881835075212160886690540418054383044801048533162140337396978286592 rfl
  have hInt115 : (293984972735507893812504287167055793637940814504610289691283699095542529158903899680500809007246581007141000606574352479377679554794327078066583316170523147991081841917 : Int) * 1099511627776 < ((1264611795783 : Int)+1) * 255604049394257418184945553695321422042793634513746608964096036789045977942622194749198400038044166419925171428759035572636104429591268553451634688000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32847188143507166878557424357970089841930121043668552478218164819536513977513328168076352434674222543043336353546874685945564011536885508650586154837859662603021713407 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P03LogY) * q11EdgeS002G000082P03LogP6) / ((1 : Rat) - (q11EdgeS002G000082P03LogY ^ 2))))) + ((q11EdgeS002G000082P03LogK : Rat) * L2.lo))) = N3.frac (1264611795783) 1099511627776 := root129_rdn_cert (1264611795783 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (36514864199179631169277936242188774577541947787678086994870862398435139706088884964171200005434880917132167346965576510376586347084466936207376384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1264611795789 : Int)-1) * 36514864199179631169277936242188774577541947787678086994870862398435139706088884964171200005434880917132167346965576510376586347084466936207376384000000000000000000000 < (41997853248092578850757387657347458623283542681335505245058054005547223049045890207340160632238449164887354141703921933596497976872022344334425023630607014854608922149 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28336249969817507066640851102852340872253692137037096416837363533265293108464882145890427350680012435981188045869595987917298334266542102854113645755267967939850010623 rfl
  have hInt119 : (41997853248092578850757387657347458623283542681335505245058054005547223049045890207340160632238449164887354141703921933596497976872022344334425023630607014854608922149 : Int) * 1099511627776 ≤ (1264611795789 : Int) * 36514864199179631169277936242188774577541947787678086994870862398435139706088884964171200005434880917132167346965576510376586347084466936207376384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8178614229362124102637085139336433705288255650640990578033498865169846597624002818280772654754868481150979301095980522459288012817924833353262738244732032060149989376 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P03LogY) * q11EdgeS002G000082P03LogP6) / ((1 : Rat) - (q11EdgeS002G000082P03LogY ^ 2))))) + ((q11EdgeS002G000082P03LogUp - q11EdgeS002G000082P03LogDown) / q11EdgeS002G000082P03LogDown)) + ((q11EdgeS002G000082P03LogK : Rat) * L2.hi))) = N3.frac (1264611795789) 1099511627776 := root129_rup_cert (1264611795789 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS002G000082P03LogPositive.lo = N3.frac (1264611795783) (1099511627776) := rfl
  have hBridge122 : q11EdgeS002G000082P03LogPositive.hi = N3.frac (1264611795789) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1264611795783 : Int) * 1099511627776 = (1264611795783 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS002G000082P03LogY) * q11EdgeS002G000082P03LogP6) / ((1 : Rat) - (q11EdgeS002G000082P03LogY ^ 2))))) + ((q11EdgeS002G000082P03LogK : Rat) * L2.lo))) = q11EdgeS002G000082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1264611795789 : Int) * 1099511627776 = (1264611795789 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS002G000082P03LogY * q11EdgeS002G000082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS002G000082P03LogY) * q11EdgeS002G000082P03LogP6) / ((1 : Rat) - (q11EdgeS002G000082P03LogY ^ 2))))) + ((q11EdgeS002G000082P03LogUp - q11EdgeS002G000082P03LogDown) / q11EdgeS002G000082P03LogDown)) + ((q11EdgeS002G000082P03LogK : Rat) * L2.hi))) = q11EdgeS002G000082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS002G000082P03LogValue : QI := ⟨((1264611795783 : Rat) / 1099511627776), ((1264611795789 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G000082P03LogValue_exact : logI q11EdgeS002G000082P03LogArgument = q11EdgeS002G000082P03LogValue := by
  refine q11LogI082_exact q11EdgeS002G000082P03LogArgument q11EdgeS002G000082P03LogK q11EdgeS002G000082P03LogPositive q11EdgeS002G000082P03LogValue q11EdgeS002G000082P03LogK_exact q11EdgeS002G000082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P03LogArgument = N3.frac (1214172919869319131491424762045279490321) (384391156759090890669429583096501562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (384391156759090890669429583096501562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 384391156759090890669429583096501562499 rfl
  have hInt7 : (0 : Int) * 384391156759090890669429583096501562500 < (1214172919869319131491424762045279490321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1214172919869319131491424762045279490320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G000082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P03LogPositive.lo = N3.frac (1264611795783) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G000082P03LogPositive.hi = N3.frac (1264611795789) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G000082P03LogValue.lo = N3.frac (1264611795783) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G000082P03LogValue.hi = N3.frac (1264611795789) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1264611795783 : Int) * 1099511627776 = (1264611795783 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G000082P03LogPositive.lo = q11EdgeS002G000082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1264611795789 : Int) * 1099511627776 = (1264611795789 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G000082P03LogPositive.hi = q11EdgeS002G000082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G000082P03AtanMagnitude : Rat := ((34735103194597119639 : Rat) / 2765054417187500000)
def q11EdgeS002G000082P03AtanReduced : Rat := ((2765054417187500000 : Rat) / 34735103194597119639)
def q11EdgeS002G000082P03AtanRatio : Rat := ((2765054417187500000 : Rat) / 34735103194597119639)
def q11EdgeS002G000082P03AtanDown : Rat := ((21881390895 : Rat) / 274877906944)
def q11EdgeS002G000082P03AtanUp : Rat := ((87525563581 : Rat) / 1099511627776)
def q11EdgeS002G000082P03AtanIndex : Nat := 0
theorem q11EdgeS002G000082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G000082P03AtanArgument = q11EdgeS002G000082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G000082P03AtanArgument = N3.frac (34735103194597119639) (2765054417187500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2765054417187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2765054417187499999 rfl
  have hInt5 : (0 : Int) * 2765054417187500000 ≤ (34735103194597119639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34735103194597119639 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G000082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G000082P03AtanMagnitude = N3.frac (34735103194597119639) (2765054417187500000) := rfl
  have hInt8 : (2765054417187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2765054417187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34735103194597119639 : Int) * 2765054417187500000 = (34735103194597119639 : Int) * 2765054417187500000 := rfl
  have hBridge11 : q11EdgeS002G000082P03AtanArgument = q11EdgeS002G000082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G000082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G000082P03AtanMagnitude = q11EdgeS002G000082P03AtanReduced := by
  have hBridge1 : q11EdgeS002G000082P03AtanMagnitude = N3.frac (34735103194597119639) (2765054417187500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2765054417187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2765054417187499999 rfl
  have hInt5 : (1 : Int) * 2765054417187500000 < (34735103194597119639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31970048777409619638 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G000082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2765054417187500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34735103194597119639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34735103194597119639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2765054417187500000 * (34735103194597119639 : Int) = (2765054417187500000 : Int) * 1 * (34735103194597119639 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G000082P03AtanMagnitude) = N3.frac (2765054417187500000) (34735103194597119639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G000082P03AtanReduced = N3.frac (2765054417187500000) (34735103194597119639) := rfl
  have hInt14 : (34735103194597119639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34735103194597119639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2765054417187500000 : Int) * 34735103194597119639 = (2765054417187500000 : Int) * 34735103194597119639 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G000082P03AtanMagnitude) = q11EdgeS002G000082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G000082P03AtanIndex_exact : atIdx q11EdgeS002G000082P03AtanReduced = q11EdgeS002G000082P03AtanIndex := by
  have hBridge1 : q11EdgeS002G000082P03AtanReduced = N3.frac (2765054417187500000) (34735103194597119639) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34735103194597119639 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34735103194597119638 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (2765054417187500000 : Int) * 8 < (1 : Int) * 34735103194597119639 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12614667857097119638 rfl
  have hBridge13 : q11EdgeS002G000082P03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G000082P03AtanIndex]
theorem q11EdgeS002G000082P03AtanRatio_exact : (q11EdgeS002G000082P03AtanReduced - (q11EdgeS002G000082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G000082P03AtanReduced * ((q11EdgeS002G000082P03AtanIndex : Rat) / 4)) = q11EdgeS002G000082P03AtanRatio := by
  have hBridge1 : q11EdgeS002G000082P03AtanReduced = N3.frac (2765054417187500000) (34735103194597119639) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G000082P03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G000082P03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G000082P03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G000082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34735103194597119639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34735103194597119639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2765054417187500000 : Int) * 1 - (0 : Int) * 34735103194597119639) * (34735103194597119639 : Int) = (2765054417187500000 : Int) * 34735103194597119639 * 1 := rfl
  have hBridge16 : (q11EdgeS002G000082P03AtanReduced - ((q11EdgeS002G000082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (2765054417187500000) (34735103194597119639) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34735103194597119639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2765054417187500000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34735103194597119639 * 1 := rfl
  have hBridge22 : (q11EdgeS002G000082P03AtanReduced * ((q11EdgeS002G000082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G000082P03AtanReduced * ((q11EdgeS002G000082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34735103194597119639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34735103194597119639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (2765054417187500000 : Int) * 1 * (34735103194597119639 : Int) = (2765054417187500000 : Int) * 34735103194597119639 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P03AtanReduced - ((q11EdgeS002G000082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P03AtanReduced * ((q11EdgeS002G000082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (2765054417187500000) (34735103194597119639) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G000082P03AtanRatio = N3.frac (2765054417187500000) (34735103194597119639) := rfl
  have hInt35 : (34735103194597119639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34735103194597119639 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (2765054417187500000 : Int) * 34735103194597119639 = (2765054417187500000 : Int) * 34735103194597119639 := rfl
  have hBridge38 : ((q11EdgeS002G000082P03AtanReduced - ((q11EdgeS002G000082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G000082P03AtanReduced * ((q11EdgeS002G000082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G000082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G000082P03AtanDown_exact : rdn q11EdgeS002G000082P03AtanRatio = q11EdgeS002G000082P03AtanDown := by
  have hBridge1 : q11EdgeS002G000082P03AtanRatio = N3.frac (2765054417187500000) (34735103194597119639) := rfl
  have hInt2 : 0 < (34735103194597119639 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (87525563580 : Int) * 34735103194597119639 ≤ (2765054417187500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14475809351838852380 rfl
  have hInt4 : (2765054417187500000 : Int) * 1099511627776 < ((87525563580 : Int)+1) * 34735103194597119639 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20259293842758267258 rfl
  have hBridge5 : (rdn q11EdgeS002G000082P03AtanRatio) = N3.frac (87525563580) 1099511627776 := root129_rdn_cert (87525563580 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87525563580 : Int) * 274877906944 = (21881390895 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G000082P03AtanRatio) = q11EdgeS002G000082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G000082P03AtanUp_exact : rup q11EdgeS002G000082P03AtanRatio = q11EdgeS002G000082P03AtanUp := by
  have hBridge1 : q11EdgeS002G000082P03AtanRatio = N3.frac (2765054417187500000) (34735103194597119639) := rfl
  have hInt2 : 0 < (34735103194597119639 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((87525563581 : Int)-1) * 34735103194597119639 < (2765054417187500000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14475809351838852379 rfl
  have hInt4 : (2765054417187500000 : Int) * 1099511627776 ≤ (87525563581 : Int) * 34735103194597119639 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20259293842758267259 rfl
  have hBridge5 : (rup q11EdgeS002G000082P03AtanRatio) = N3.frac (87525563581) 1099511627776 := root129_rup_cert (87525563581 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G000082P03AtanUp = N3.frac (87525563581) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (87525563581 : Int) * 1099511627776 = (87525563581 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G000082P03AtanRatio) = q11EdgeS002G000082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G000082P03AtanH0 : Rat := ((27031876871105558245934249523154011749468528544937268638644283512101830231263197958418443629483491750980047618380511 : Rat) / (11 * 2 ^ 380))
def q11EdgeS002G000082P03AtanH1 : Rat := ((357161355499433865893060812649612367291286166958741610257835890519794535282473216237881870211 : Rat) / (33 * 2 ^ 304))
def q11EdgeS002G000082P03AtanH2 : Rat := ((4723578905731642999112793908708577046083616873455040717365333346292891 : Rat) / (55 * 2 ^ 228))
def q11EdgeS002G000082P03AtanH3 : Rat := ((62490991019727734531528225640132943003128082631 : Rat) / (77 * 2 ^ 152))
def q11EdgeS002G000082P03AtanH4 : Rat := ((826827343577559457501271 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G000082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G000082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G000082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G000082P03AtanP1 : Rat := ((478795267499788901025 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G000082P03AtanP2 : Rat := ((229244908180194409869591842937777246050625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G000082P03AtanP3 : Rat := ((109761377135100727310375058399986841656509789651767890264390625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G000082P03AtanP4 : Rat := ((52553227926545765857807773411892847165714945490399762348376601212794462160062890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G000082P03AtanP5 : Rat := ((25162236823067856382333204647863450223330821321977358815392198706248763039015934865772451625353525390625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G000082P03AtanP6 : Rat := ((12047559910593812744828752112668266205542986125568744485492213331552393913439862030847543421233119644350989653964902587890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G000082P03AtanH6_exact : hsum (-q11EdgeS002G000082P03AtanDown ^ 2) 6 0 = q11EdgeS002G000082P03AtanH6 := by
  have hBridge1 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21881390895 : Int) * (21881390895 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478795267499788901025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03AtanDown ^ 2) = (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) := pow_two q11EdgeS002G000082P03AtanDown
  have hBridge8 : (q11EdgeS002G000082P03AtanDown ^ 2) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P03AtanDown ^ 2)) = N3.frac (-478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G000082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G000082P03AtanH5_exact : hsum (-q11EdgeS002G000082P03AtanDown ^ 2) 5 1 = q11EdgeS002G000082P03AtanH5 := by
  have hBridge1 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21881390895 : Int) * (21881390895 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478795267499788901025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03AtanDown ^ 2) = (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) := pow_two q11EdgeS002G000082P03AtanDown
  have hBridge8 : (q11EdgeS002G000082P03AtanDown ^ 2) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P03AtanDown ^ 2)) = N3.frac (-478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-478795267499788901025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH6)) = q11EdgeS002G000082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P03AtanDown ^ 2) 5 0 q11EdgeS002G000082P03AtanH6 q11EdgeS002G000082P03AtanH5 q11EdgeS002G000082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f4bbc3e8a63f0d39 : q11EdgeS002G000082P03AtanH4 = N3.frac (826827343577559457501271) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P03AtanH4_exact : hsum (-q11EdgeS002G000082P03AtanDown ^ 2) 4 2 = q11EdgeS002G000082P03AtanH4 := by
  have hBridge1 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21881390895 : Int) * (21881390895 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478795267499788901025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03AtanDown ^ 2) = (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) := pow_two q11EdgeS002G000082P03AtanDown
  have hBridge8 : (q11EdgeS002G000082P03AtanDown ^ 2) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P03AtanDown ^ 2)) = N3.frac (-478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P03AtanH4 = N3.frac (826827343577559457501271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f4bbc3e8a63f0d39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-478795267499788901025 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-478795267499788901025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH5) = N3.frac (-478795267499788901025) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-478795267499788901025 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826827343577559457501271 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH5)) = N3.frac (826827343577559457501271) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826827343577559457501271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826827343577559457501271 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH5)) = q11EdgeS002G000082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P03AtanDown ^ 2) 4 1 q11EdgeS002G000082P03AtanH5 q11EdgeS002G000082P03AtanH4 q11EdgeS002G000082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_83e4caf5845d9605 : q11EdgeS002G000082P03AtanH3 = N3.frac (62490991019727734531528225640132943003128082631) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P03AtanH3_exact : hsum (-q11EdgeS002G000082P03AtanDown ^ 2) 3 3 = q11EdgeS002G000082P03AtanH3 := by
  have hBridge1 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21881390895 : Int) * (21881390895 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478795267499788901025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03AtanDown ^ 2) = (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) := pow_two q11EdgeS002G000082P03AtanDown
  have hBridge8 : (q11EdgeS002G000082P03AtanDown ^ 2) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P03AtanDown ^ 2)) = N3.frac (-478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P03AtanH3 = N3.frac (62490991019727734531528225640132943003128082631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_83e4caf5845d9605
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P03AtanH4 = N3.frac (826827343577559457501271) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_f4bbc3e8a63f0d39
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-478795267499788901025 : Int) * (826827343577559457501271 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-43986779904928605005193859377834713958966975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH4) = N3.frac (-43986779904928605005193859377834713958966975) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-43986779904928605005193859377834713958966975 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62490991019727734531528225640132943003128082631 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH4)) = N3.frac (62490991019727734531528225640132943003128082631) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62490991019727734531528225640132943003128082631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62490991019727734531528225640132943003128082631 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH4)) = q11EdgeS002G000082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P03AtanDown ^ 2) 3 2 q11EdgeS002G000082P03AtanH4 q11EdgeS002G000082P03AtanH3 q11EdgeS002G000082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_147889eaa684b322 : q11EdgeS002G000082P03AtanH2 = N3.frac (4723578905731642999112793908708577046083616873455040717365333346292891) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P03AtanH2_exact : hsum (-q11EdgeS002G000082P03AtanDown ^ 2) 2 4 = q11EdgeS002G000082P03AtanH2 := by
  have hBridge1 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21881390895 : Int) * (21881390895 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478795267499788901025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03AtanDown ^ 2) = (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) := pow_two q11EdgeS002G000082P03AtanDown
  have hBridge8 : (q11EdgeS002G000082P03AtanDown ^ 2) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P03AtanDown ^ 2)) = N3.frac (-478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P03AtanH2 = N3.frac (4723578905731642999112793908708577046083616873455040717365333346292891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_147889eaa684b322
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P03AtanH3 = N3.frac (62490991019727734531528225640132943003128082631) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_83e4caf5845d9605
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-478795267499788901025 : Int) * (62490991019727734531528225640132943003128082631 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-4274341537373920949720149321375590495304108982420007861780411513825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH3) = N3.frac (-4274341537373920949720149321375590495304108982420007861780411513825) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-4274341537373920949720149321375590495304108982420007861780411513825 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4723578905731642999112793908708577046083616873455040717365333346292891 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH3)) = N3.frac (4723578905731642999112793908708577046083616873455040717365333346292891) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4723578905731642999112793908708577046083616873455040717365333346292891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4723578905731642999112793908708577046083616873455040717365333346292891 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH3)) = q11EdgeS002G000082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P03AtanDown ^ 2) 2 3 q11EdgeS002G000082P03AtanH3 q11EdgeS002G000082P03AtanH2 q11EdgeS002G000082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_d3cb9fde5e184cec : q11EdgeS002G000082P03AtanH1 = N3.frac (357161355499433865893060812649612367291286166958741610257835890519794535282473216237881870211) (((33 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P03AtanH1_exact : hsum (-q11EdgeS002G000082P03AtanDown ^ 2) 1 5 = q11EdgeS002G000082P03AtanH1 := by
  have hBridge1 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21881390895 : Int) * (21881390895 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478795267499788901025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03AtanDown ^ 2) = (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) := pow_two q11EdgeS002G000082P03AtanDown
  have hBridge8 : (q11EdgeS002G000082P03AtanDown ^ 2) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P03AtanDown ^ 2)) = N3.frac (-478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P03AtanH1 = N3.frac (357161355499433865893060812649612367291286166958741610257835890519794535282473216237881870211) (((33 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d3cb9fde5e184cec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P03AtanH2 = N3.frac (4723578905731642999112793908708577046083616873455040717365333346292891) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_147889eaa684b322
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((11 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-478795267499788901025 : Int) * (4723578905731642999112793908708577046083616873455040717365333346292891 : Int) * (((11 * 2 ^ 304 : Nat) : Int) : Int) = (-452325445145228430061876170146063017924090108821056618041609522192191158624681350132022655 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH2) = N3.frac (-452325445145228430061876170146063017924090108821056618041609522192191158624681350132022655) (((11 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 304 : Nat) : Int) + (-452325445145228430061876170146063017924090108821056618041609522192191158624681350132022655 : Int) * 3) * (((33 * 2 ^ 304 : Nat) : Int) : Int) = (357161355499433865893060812649612367291286166958741610257835890519794535282473216237881870211 : Int) * 3 * ((11 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH2)) = N3.frac (357161355499433865893060812649612367291286166958741610257835890519794535282473216237881870211) (((33 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt31 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt32 : (357161355499433865893060812649612367291286166958741610257835890519794535282473216237881870211 : Int) * ((33 * 2 ^ 304 : Nat) : Int) = (357161355499433865893060812649612367291286166958741610257835890519794535282473216237881870211 : Int) * ((33 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH2)) = q11EdgeS002G000082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P03AtanDown ^ 2) 1 4 q11EdgeS002G000082P03AtanH2 q11EdgeS002G000082P03AtanH1 q11EdgeS002G000082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_86a9c0acf22c477e : q11EdgeS002G000082P03AtanH0 = N3.frac (27031876871105558245934249523154011749468528544937268638644283512101830231263197958418443629483491750980047618380511) (((11 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P03AtanH0_exact : hsum (-q11EdgeS002G000082P03AtanDown ^ 2) 0 6 = q11EdgeS002G000082P03AtanH0 := by
  have hBridge1 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21881390895 : Int) * (21881390895 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478795267499788901025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G000082P03AtanDown ^ 2) = (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) := pow_two q11EdgeS002G000082P03AtanDown
  have hBridge8 : (q11EdgeS002G000082P03AtanDown ^ 2) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G000082P03AtanDown ^ 2)) = N3.frac (-478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G000082P03AtanH0 = N3.frac (27031876871105558245934249523154011749468528544937268638644283512101830231263197958418443629483491750980047618380511) (((11 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_86a9c0acf22c477e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G000082P03AtanH1 = N3.frac (357161355499433865893060812649612367291286166958741610257835890519794535282473216237881870211) (((33 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d3cb9fde5e184cec
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((33 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 33 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 32)
  have hInt22 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-478795267499788901025 : Int) * (357161355499433865893060812649612367291286166958741610257835890519794535282473216237881870211 : Int) * (((11 * 2 ^ 380 : Nat) : Int) : Int) = (-57002388915646212507590545694722741523792203507725945570168203317103486641134336928864420749887752074509124955425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((33 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH1) = N3.frac (-57002388915646212507590545694722741523792203507725945570168203317103486641134336928864420749887752074509124955425) (((11 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 380 : Nat) : Int) + (-57002388915646212507590545694722741523792203507725945570168203317103486641134336928864420749887752074509124955425 : Int) * 1) * (((11 * 2 ^ 380 : Nat) : Int) : Int) = (27031876871105558245934249523154011749468528544937268638644283512101830231263197958418443629483491750980047618380511 : Int) * 1 * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH1)) = N3.frac (27031876871105558245934249523154011749468528544937268638644283512101830231263197958418443629483491750980047618380511) (((11 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt31 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (27031876871105558245934249523154011749468528544937268638644283512101830231263197958418443629483491750980047618380511 : Int) * ((11 * 2 ^ 380 : Nat) : Int) = (27031876871105558245934249523154011749468528544937268638644283512101830231263197958418443629483491750980047618380511 : Int) * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G000082P03AtanDown ^ 2)) * q11EdgeS002G000082P03AtanH1)) = q11EdgeS002G000082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G000082P03AtanDown ^ 2) 0 5 q11EdgeS002G000082P03AtanH1 q11EdgeS002G000082P03AtanH0 q11EdgeS002G000082P03AtanH1_exact hBridge33
theorem q11EdgeS002G000082P03AtanP0_exact : (q11EdgeS002G000082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G000082P03AtanP0 := by
  have hBridge1 : q11EdgeS002G000082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G000082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9c9481ea782bd240 : q11EdgeS002G000082P03AtanP1 = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P03AtanP1_exact : (q11EdgeS002G000082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G000082P03AtanP1 := by
  have hBridge1 : q11EdgeS002G000082P03AtanP1 = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9c9481ea782bd240
  have hBridge2 : q11EdgeS002G000082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21881390895 : Int) * (21881390895 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478795267499788901025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P03AtanDown ^ 2) = (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) := pow_two q11EdgeS002G000082P03AtanDown
  have hBridge10 : (q11EdgeS002G000082P03AtanDown ^ 2) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (478795267499788901025 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478795267499788901025 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P03AtanP0 * (q11EdgeS002G000082P03AtanDown ^ 2)) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (478795267499788901025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (478795267499788901025 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P03AtanP0 * (q11EdgeS002G000082P03AtanDown ^ 2)) = q11EdgeS002G000082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P03AtanDown ^ 2) 0 q11EdgeS002G000082P03AtanP0 q11EdgeS002G000082P03AtanP1 q11EdgeS002G000082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ecf2cbd98522b745 : q11EdgeS002G000082P03AtanP2 = N3.frac (229244908180194409869591842937777246050625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P03AtanP2_exact : (q11EdgeS002G000082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G000082P03AtanP2 := by
  have hBridge1 : q11EdgeS002G000082P03AtanP2 = N3.frac (229244908180194409869591842937777246050625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ecf2cbd98522b745
  have hBridge2 : q11EdgeS002G000082P03AtanP1 = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9c9481ea782bd240
  have hBridge3 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21881390895 : Int) * (21881390895 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478795267499788901025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P03AtanDown ^ 2) = (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) := pow_two q11EdgeS002G000082P03AtanDown
  have hBridge10 : (q11EdgeS002G000082P03AtanDown ^ 2) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (478795267499788901025 : Int) * (478795267499788901025 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (229244908180194409869591842937777246050625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P03AtanP1 * (q11EdgeS002G000082P03AtanDown ^ 2)) = N3.frac (229244908180194409869591842937777246050625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (229244908180194409869591842937777246050625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (229244908180194409869591842937777246050625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P03AtanP1 * (q11EdgeS002G000082P03AtanDown ^ 2)) = q11EdgeS002G000082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P03AtanDown ^ 2) 1 q11EdgeS002G000082P03AtanP1 q11EdgeS002G000082P03AtanP2 q11EdgeS002G000082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_75a2c7abfbf580b4 : q11EdgeS002G000082P03AtanP3 = N3.frac (109761377135100727310375058399986841656509789651767890264390625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P03AtanP3_exact : (q11EdgeS002G000082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G000082P03AtanP3 := by
  have hBridge1 : q11EdgeS002G000082P03AtanP3 = N3.frac (109761377135100727310375058399986841656509789651767890264390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_75a2c7abfbf580b4
  have hBridge2 : q11EdgeS002G000082P03AtanP2 = N3.frac (229244908180194409869591842937777246050625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_ecf2cbd98522b745
  have hBridge3 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21881390895 : Int) * (21881390895 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478795267499788901025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P03AtanDown ^ 2) = (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) := pow_two q11EdgeS002G000082P03AtanDown
  have hBridge10 : (q11EdgeS002G000082P03AtanDown ^ 2) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (229244908180194409869591842937777246050625 : Int) * (478795267499788901025 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (109761377135100727310375058399986841656509789651767890264390625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P03AtanP2 * (q11EdgeS002G000082P03AtanDown ^ 2)) = N3.frac (109761377135100727310375058399986841656509789651767890264390625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109761377135100727310375058399986841656509789651767890264390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (109761377135100727310375058399986841656509789651767890264390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P03AtanP2 * (q11EdgeS002G000082P03AtanDown ^ 2)) = q11EdgeS002G000082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P03AtanDown ^ 2) 2 q11EdgeS002G000082P03AtanP2 q11EdgeS002G000082P03AtanP3 q11EdgeS002G000082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_34e98984ae4995e1 : q11EdgeS002G000082P03AtanP4 = N3.frac (52553227926545765857807773411892847165714945490399762348376601212794462160062890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P03AtanP4_exact : (q11EdgeS002G000082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G000082P03AtanP4 := by
  have hBridge1 : q11EdgeS002G000082P03AtanP4 = N3.frac (52553227926545765857807773411892847165714945490399762348376601212794462160062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_34e98984ae4995e1
  have hBridge2 : q11EdgeS002G000082P03AtanP3 = N3.frac (109761377135100727310375058399986841656509789651767890264390625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_75a2c7abfbf580b4
  have hBridge3 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21881390895 : Int) * (21881390895 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478795267499788901025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P03AtanDown ^ 2) = (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) := pow_two q11EdgeS002G000082P03AtanDown
  have hBridge10 : (q11EdgeS002G000082P03AtanDown ^ 2) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109761377135100727310375058399986841656509789651767890264390625 : Int) * (478795267499788901025 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (52553227926545765857807773411892847165714945490399762348376601212794462160062890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P03AtanP3 * (q11EdgeS002G000082P03AtanDown ^ 2)) = N3.frac (52553227926545765857807773411892847165714945490399762348376601212794462160062890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52553227926545765857807773411892847165714945490399762348376601212794462160062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (52553227926545765857807773411892847165714945490399762348376601212794462160062890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P03AtanP3 * (q11EdgeS002G000082P03AtanDown ^ 2)) = q11EdgeS002G000082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P03AtanDown ^ 2) 3 q11EdgeS002G000082P03AtanP3 q11EdgeS002G000082P03AtanP4 q11EdgeS002G000082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_18db6cb983480d53 : q11EdgeS002G000082P03AtanP5 = N3.frac (25162236823067856382333204647863450223330821321977358815392198706248763039015934865772451625353525390625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P03AtanP5_exact : (q11EdgeS002G000082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G000082P03AtanP5 := by
  have hBridge1 : q11EdgeS002G000082P03AtanP5 = N3.frac (25162236823067856382333204647863450223330821321977358815392198706248763039015934865772451625353525390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_18db6cb983480d53
  have hBridge2 : q11EdgeS002G000082P03AtanP4 = N3.frac (52553227926545765857807773411892847165714945490399762348376601212794462160062890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_34e98984ae4995e1
  have hBridge3 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21881390895 : Int) * (21881390895 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478795267499788901025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P03AtanDown ^ 2) = (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) := pow_two q11EdgeS002G000082P03AtanDown
  have hBridge10 : (q11EdgeS002G000082P03AtanDown ^ 2) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52553227926545765857807773411892847165714945490399762348376601212794462160062890625 : Int) * (478795267499788901025 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (25162236823067856382333204647863450223330821321977358815392198706248763039015934865772451625353525390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P03AtanP4 * (q11EdgeS002G000082P03AtanDown ^ 2)) = N3.frac (25162236823067856382333204647863450223330821321977358815392198706248763039015934865772451625353525390625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25162236823067856382333204647863450223330821321977358815392198706248763039015934865772451625353525390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (25162236823067856382333204647863450223330821321977358815392198706248763039015934865772451625353525390625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P03AtanP4 * (q11EdgeS002G000082P03AtanDown ^ 2)) = q11EdgeS002G000082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P03AtanDown ^ 2) 4 q11EdgeS002G000082P03AtanP4 q11EdgeS002G000082P03AtanP5 q11EdgeS002G000082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_deef00da07dbdf5e : q11EdgeS002G000082P03AtanP6 = N3.frac (12047559910593812744828752112668266205542986125568744485492213331552393913439862030847543421233119644350989653964902587890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P03AtanP6_exact : (q11EdgeS002G000082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G000082P03AtanP6 := by
  have hBridge1 : q11EdgeS002G000082P03AtanP6 = N3.frac (12047559910593812744828752112668266205542986125568744485492213331552393913439862030847543421233119644350989653964902587890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_deef00da07dbdf5e
  have hBridge2 : q11EdgeS002G000082P03AtanP5 = N3.frac (25162236823067856382333204647863450223330821321977358815392198706248763039015934865772451625353525390625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_18db6cb983480d53
  have hBridge3 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21881390895 : Int) * (21881390895 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (478795267499788901025 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G000082P03AtanDown ^ 2) = (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanDown) := pow_two q11EdgeS002G000082P03AtanDown
  have hBridge10 : (q11EdgeS002G000082P03AtanDown ^ 2) = N3.frac (478795267499788901025) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25162236823067856382333204647863450223330821321977358815392198706248763039015934865772451625353525390625 : Int) * (478795267499788901025 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (12047559910593812744828752112668266205542986125568744485492213331552393913439862030847543421233119644350989653964902587890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G000082P03AtanP5 * (q11EdgeS002G000082P03AtanDown ^ 2)) = N3.frac (12047559910593812744828752112668266205542986125568744485492213331552393913439862030847543421233119644350989653964902587890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12047559910593812744828752112668266205542986125568744485492213331552393913439862030847543421233119644350989653964902587890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (12047559910593812744828752112668266205542986125568744485492213331552393913439862030847543421233119644350989653964902587890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G000082P03AtanP5 * (q11EdgeS002G000082P03AtanDown ^ 2)) = q11EdgeS002G000082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G000082P03AtanDown ^ 2) 5 q11EdgeS002G000082P03AtanP5 q11EdgeS002G000082P03AtanP6 q11EdgeS002G000082P03AtanP5_exact hBridge19
def q11EdgeS002G000082P03AtanSeries : QI := ⟨((44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295 : Rat) / (11 * 2 ^ 494)), ((44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369 : Rat) / (11 * 2 ^ 494))⟩
def q11EdgeS002G000082P03AtanShifted : QI := ⟨((44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295 : Rat) / (11 * 2 ^ 494)), ((44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369 : Rat) / (11 * 2 ^ 494))⟩
def q11EdgeS002G000082P03AtanPositive : QI := ⟨((80018989371034666931574644333981881046008566175767400363061008256804849136253561958423622823406602612664902471736076798256383768353627154829519374515140566573638327 : Rat) / (1049041748046875 * 2 ^ 494)), ((80018989371083508463940101919523520800390263117977708430020196377965090440981192265089098070658579466543036743948035190075684620797089606935350075286293087674178889 : Rat) / (1049041748046875 * 2 ^ 494))⟩
def q11EdgeS002G000082P03AtanValue : QI := ⟨((1639767440251 : Rat) / 1099511627776), ((1639767440253 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_afb1d7da4d77b52a : q11EdgeS002G000082P03AtanSeries.lo = N3.frac (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295) (((11 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6835abb70c4f0943 : q11EdgeS002G000082P03AtanSeries.hi = N3.frac (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369) (((11 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P03AtanSeries_exact : atser q11EdgeS002G000082P03AtanRatio = q11EdgeS002G000082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G000082P03AtanRatio q11EdgeS002G000082P03AtanDown q11EdgeS002G000082P03AtanUp q11EdgeS002G000082P03AtanH0 q11EdgeS002G000082P03AtanP6 q11EdgeS002G000082P03AtanSeries
    q11EdgeS002G000082P03AtanDown_exact q11EdgeS002G000082P03AtanUp_exact q11EdgeS002G000082P03AtanH0_exact q11EdgeS002G000082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P03AtanDown = N3.frac (21881390895) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G000082P03AtanUp = N3.frac (87525563581) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G000082P03AtanH0 = N3.frac (27031876871105558245934249523154011749468528544937268638644283512101830231263197958418443629483491750980047618380511) (((11 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_86a9c0acf22c477e
  have hBridge7 : q11EdgeS002G000082P03AtanP6 = N3.frac (12047559910593812744828752112668266205542986125568744485492213331552393913439862030847543421233119644350989653964902587890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_deef00da07dbdf5e
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (21881390895 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21881390895 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G000082P03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((11 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt15 : (21881390895 : Int) * (27031876871105558245934249523154011749468528544937268638644283512101830231263197958418443629483491750980047618380511 : Int) * (((11 * 2 ^ 418 : Nat) : Int) : Int) = (591495064442170250786477858284600284377543681592237948335800070385503610335198284155919921034250829952702421283497748040847345 : Int) * 274877906944 * ((11 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanH0) = N3.frac (591495064442170250786477858284600284377543681592237948335800070385503610335198284155919921034250829952702421283497748040847345) (((11 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21881390895 : Int) * (12047559910593812744828752112668266205542986125568744485492213331552393913439862030847543421233119644350989653964902587890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (263617367734634468238030814812351414305404495139131252281430776386428168392996415171843645750487533858347383198506820136231859130859375 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanP6) = N3.frac (263617367734634468238030814812351414305404495139131252281430776386428168392996415171843645750487533858347383198506820136231859130859375) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (263617367734634468238030814812351414305404495139131252281430776386428168392996415171843645750487533858347383198506820136231859130859375 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (20278259056510343710617754985565493408108038087625480944725444337417551414845878090141818903883656450642106399885140010479373779296875 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanP6) / (13 : Rat)) = N3.frac (20278259056510343710617754985565493408108038087625480944725444337417551414845878090141818903883656450642106399885140010479373779296875) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt30 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : ((591495064442170250786477858284600284377543681592237948335800070385503610335198284155919921034250829952702421283497748040847345 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (20278259056510343710617754985565493408108038087625480944725444337417551414845878090141818903883656450642106399885140010479373779296875 : Int) * ((11 * 2 ^ 418 : Nat) : Int)) * (((11 * 2 ^ 494 : Nat) : Int) : Int) = (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295 : Int) * ((11 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanH0) - ((q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanP6) / (13 : Rat))) = N3.frac (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295) (((11 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((11 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt35 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt37 : ((591495064442170250786477858284600284377543681592237948335800070385503610335198284155919921034250829952702421283497748040847345 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (20278259056510343710617754985565493408108038087625480944725444337417551414845878090141818903883656450642106399885140010479373779296875 : Int) * ((11 * 2 ^ 418 : Nat) : Int)) * (((11 * 2 ^ 494 : Nat) : Int) : Int) = (44692103473672633802746223463021822376861067360195748770999544442804160426519108236783338072395638024977831807243620099976201722140239187982600059545 : Int) * ((11 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanH0) + ((q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanP6) / (13 : Rat))) = N3.frac (44692103473672633802746223463021822376861067360195748770999544442804160426519108236783338072395638024977831807243620099976201722140239187982600059545) (((11 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((87525563581 : Int) * 274877906944 - (21881390895 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G000082P03AtanUp - q11EdgeS002G000082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt47 : ((44692103473672633802746223463021822376861067360195748770999544442804160426519108236783338072395638024977831807243620099976201722140239187982600059545 : Int) * 1099511627776 + (1 : Int) * ((11 * 2 ^ 494 : Nat) : Int)) * (((11 * 2 ^ 494 : Nat) : Int) : Int) = (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369 : Int) * ((11 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanH0) + ((q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P03AtanUp - q11EdgeS002G000082P03AtanDown)) = N3.frac (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369) (((11 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G000082P03AtanSeries.lo = N3.frac (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295) (((11 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_afb1d7da4d77b52a
  have hBridge52 : q11EdgeS002G000082P03AtanSeries.hi = N3.frac (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369) (((11 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6835abb70c4f0943
  have hInt53 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt54 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt55 : (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295 : Int) * ((11 * 2 ^ 494 : Nat) : Int) = (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295 : Int) * ((11 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanH0) - ((q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanP6) / (13 : Rat))) = q11EdgeS002G000082P03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt58 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt59 : (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369 : Int) * ((11 * 2 ^ 494 : Nat) : Int) = (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369 : Int) * ((11 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanH0) + ((q11EdgeS002G000082P03AtanDown * q11EdgeS002G000082P03AtanP6) / (13 : Rat))) + (q11EdgeS002G000082P03AtanUp - q11EdgeS002G000082P03AtanDown)) = q11EdgeS002G000082P03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_d5e252c66dc7732d : q11EdgeS002G000082P03AtanShifted.lo = N3.frac (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295) (((11 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_563b137243a93e24 : q11EdgeS002G000082P03AtanShifted.hi = N3.frac (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369) (((11 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P03AtanShifted_exact : atanS q11EdgeS002G000082P03AtanReduced = q11EdgeS002G000082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G000082P03AtanReduced q11EdgeS002G000082P03AtanRatio q11EdgeS002G000082P03AtanIndex q11EdgeS002G000082P03AtanSeries q11EdgeS002G000082P03AtanShifted
    q11EdgeS002G000082P03AtanIndex_exact q11EdgeS002G000082P03AtanRatio_exact q11EdgeS002G000082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P03AtanSeries.lo = N3.frac (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295) (((11 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_afb1d7da4d77b52a
  have hBridge5 : q11EdgeS002G000082P03AtanSeries.hi = N3.frac (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369) (((11 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6835abb70c4f0943
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt8 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt9 : ((0 : Int) * ((11 * 2 ^ 494 : Nat) : Int) + (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295 : Int) * 1) * (((11 * 2 ^ 494 : Nat) : Int) : Int) = (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295 : Int) * 1 * ((11 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G000082P03AtanSeries.lo) = N3.frac (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295) (((11 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt13 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt14 : ((0 : Int) * ((11 * 2 ^ 494 : Nat) : Int) + (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369 : Int) * 1) * (((11 * 2 ^ 494 : Nat) : Int) : Int) = (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369 : Int) * 1 * ((11 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G000082P03AtanSeries.hi) = N3.frac (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369) (((11 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G000082P03AtanShifted.lo = N3.frac (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295) (((11 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5e252c66dc7732d
  have hBridge17 : q11EdgeS002G000082P03AtanShifted.hi = N3.frac (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369) (((11 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_563b137243a93e24
  have hInt18 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt19 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt20 : (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295 : Int) * ((11 * 2 ^ 494 : Nat) : Int) = (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295 : Int) * ((11 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G000082P03AtanSeries.lo) = q11EdgeS002G000082P03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt24 : (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369 : Int) * ((11 * 2 ^ 494 : Nat) : Int) = (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369 : Int) * ((11 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G000082P03AtanSeries.hi) = q11EdgeS002G000082P03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G000082P03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_26c02e77472259b3 : q11EdgeS002G000082P03AtanPositive.lo = N3.frac (80018989371034666931574644333981881046008566175767400363061008256804849136253561958423622823406602612664902471736076798256383768353627154829519374515140566573638327) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_330032864928ff47 : q11EdgeS002G000082P03AtanPositive.hi = N3.frac (80018989371083508463940101919523520800390263117977708430020196377965090440981192265089098070658579466543036743948035190075684620797089606935350075286293087674178889) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G000082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G000082P03AtanPositive_exact : atanP q11EdgeS002G000082P03AtanMagnitude = q11EdgeS002G000082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G000082P03AtanMagnitude q11EdgeS002G000082P03AtanReduced q11EdgeS002G000082P03AtanShifted q11EdgeS002G000082P03AtanPositive
    q11EdgeS002G000082P03AtanReduced_exact q11EdgeS002G000082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P03AtanMagnitude = N3.frac (34735103194597119639) (2765054417187500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2765054417187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2765054417187499999 rfl
  have hInt7 : (1 : Int) * 2765054417187500000 < (34735103194597119639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31970048777409619638 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G000082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G000082P03AtanShifted.lo = N3.frac (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295) (((11 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_d5e252c66dc7732d
  have hBridge24 : q11EdgeS002G000082P03AtanShifted.hi = N3.frac (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369) (((11 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_563b137243a93e24
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt32 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt33 : ((157079632679489661923 : Int) * ((11 * 2 ^ 494 : Nat) : Int) - (44692103474184328264650330713968546337614222552380712288923416357242329526742278295615170210417276524680321357398396915187013111405447547529144777369 : Int) * 100000000000000000000) * (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) = (80018989371034666931574644333981881046008566175767400363061008256804849136253561958423622823406602612664902471736076798256383768353627154829519374515140566573638327 : Int) * 100000000000000000000 * ((11 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P03AtanShifted.hi) = N3.frac (80018989371034666931574644333981881046008566175767400363061008256804849136253561958423622823406602612664902471736076798256383768353627154829519374515140566573638327) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((11 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt42 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt43 : ((314159265358979323847 : Int) * ((11 * 2 ^ 494 : Nat) : Int) - (44692103473672187681046980235460188786251384919340770394161616682223376466743685050652211463077654904961946366801705973635404249060008641759455528295 : Int) * 200000000000000000000) * (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) = (80018989371083508463940101919523520800390263117977708430020196377965090440981192265089098070658579466543036743948035190075684620797089606935350075286293087674178889 : Int) * 200000000000000000000 * ((11 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P03AtanShifted.lo) = N3.frac (80018989371083508463940101919523520800390263117977708430020196377965090440981192265089098070658579466543036743948035190075684620797089606935350075286293087674178889) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G000082P03AtanPositive.lo = N3.frac (80018989371034666931574644333981881046008566175767400363061008256804849136253561958423622823406602612664902471736076798256383768353627154829519374515140566573638327) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26c02e77472259b3
  have hBridge46 : q11EdgeS002G000082P03AtanPositive.hi = N3.frac (80018989371083508463940101919523520800390263117977708430020196377965090440981192265089098070658579466543036743948035190075684620797089606935350075286293087674178889) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_330032864928ff47
  have hInt47 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt48 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt49 : (80018989371034666931574644333981881046008566175767400363061008256804849136253561958423622823406602612664902471736076798256383768353627154829519374515140566573638327 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) = (80018989371034666931574644333981881046008566175767400363061008256804849136253561958423622823406602612664902471736076798256383768353627154829519374515140566573638327 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G000082P03AtanShifted.hi) = q11EdgeS002G000082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt52 : (((1049041748046875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt53 : (80018989371083508463940101919523520800390263117977708430020196377965090440981192265089098070658579466543036743948035190075684620797089606935350075286293087674178889 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) = (80018989371083508463940101919523520800390263117977708430020196377965090440981192265089098070658579466543036743948035190075684620797089606935350075286293087674178889 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G000082P03AtanShifted.lo) = q11EdgeS002G000082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G000082P03AtanValue_exact : atanI q11EdgeS002G000082P03AtanArgument = q11EdgeS002G000082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G000082P03AtanArgument q11EdgeS002G000082P03AtanMagnitude q11EdgeS002G000082P03AtanPositive q11EdgeS002G000082P03AtanValue
    q11EdgeS002G000082P03AtanMagnitude_exact q11EdgeS002G000082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P03AtanArgument = N3.frac (34735103194597119639) (2765054417187500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2765054417187500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2765054417187499999 rfl
  have hInt7 : (0 : Int) * 2765054417187500000 ≤ (34735103194597119639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34735103194597119639 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G000082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G000082P03AtanPositive.lo = N3.frac (80018989371034666931574644333981881046008566175767400363061008256804849136253561958423622823406602612664902471736076798256383768353627154829519374515140566573638327) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26c02e77472259b3
  have hBridge10 : q11EdgeS002G000082P03AtanPositive.hi = N3.frac (80018989371083508463940101919523520800390263117977708430020196377965090440981192265089098070658579466543036743948035190075684620797089606935350075286293087674178889) (((1049041748046875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_330032864928ff47
  have hInt11 : 0 < ((1049041748046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt12 : (1639767440251 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) ≤ (80018989371034666931574644333981881046008566175767400363061008256804849136253561958423622823406602612664902471736076798256383768353627154829519374515140566573638327 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11501496293140418842263388013953846646393432273391573254020757467817794695477943414628307687416120328538232656180769670796509137821378039448112710831971890471370752 rfl
  have hInt13 : (80018989371034666931574644333981881046008566175767400363061008256804849136253561958423622823406602612664902471736076798256383768353627154829519374515140566573638327 : Int) * 1099511627776 < ((1639767440251 : Int)+1) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 42153556915415697634607814373116199233660598303662618401371002775743282065486778181189453458987647925771292722468406660219002944166389364253749689168028109528629247 rfl
  have hBridge14 : (rdn q11EdgeS002G000082P03AtanPositive.lo) = N3.frac (1639767440251) 1099511627776 := root129_rdn_cert (1639767440251 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1049041748046875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1049041748046875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1049041748046874)
  have hInt16 : ((1639767440253 : Int)-1) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) < (80018989371083508463940101919523520800390263117977708430020196377965090440981192265089098070658579466543036743948035190075684620797089606935350075286293087674178889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11548275838802759959367274595296234117117027725058315254929023918283560739419973625467687982435064047892162759554275664156784780251963461310937249653512168605220863 rfl
  have hInt17 : (80018989371083508463940101919523520800390263117977708430020196377965090440981192265089098070658579466543036743948035190075684620797089606935350075286293087674178889 : Int) * 1099511627776 ≤ (1639767440253 : Int) * ((1049041748046875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42106777369753356517503927791773811762937002851995876400462736325277516021544747970350073163968704206417362619094900666858727301735803942390925150346487831394779136 rfl
  have hBridge18 : (rup q11EdgeS002G000082P03AtanPositive.hi) = N3.frac (1639767440253) 1099511627776 := root129_rup_cert (1639767440253 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G000082P03AtanValue.lo = N3.frac (1639767440251) (1099511627776) := rfl
  have hBridge20 : q11EdgeS002G000082P03AtanValue.hi = N3.frac (1639767440253) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1639767440251 : Int) * 1099511627776 = (1639767440251 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G000082P03AtanPositive.lo) = q11EdgeS002G000082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1639767440253 : Int) * 1099511627776 = (1639767440253 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G000082P03AtanPositive.hi) = q11EdgeS002G000082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G000082P03 : EV := ⟨⟨((-596473277995 : Rat) / 1099511627776), ((-149118319497 : Rat) / 274877906944)⟩, ⟨((1264611795783 : Rat) / 2199023255552), ((1264611795789 : Rat) / 2199023255552)⟩, ⟨((1639767440251 : Rat) / 1099511627776), ((1639767440253 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS002G000082P03AtU_exact : edge q11EdgeS002G000082P03U q11EdgeS002G000082Y = q11EdgeS002G000082P03 := by
  refine q11Edge082_exact q11EdgeS002G000082P03U q11EdgeS002G000082Y q11EdgeS002G000082P03LogArgument q11EdgeS002G000082P03AtanArgument q11EdgeS002G000082P03LogValue q11EdgeS002G000082P03AtanValue q11EdgeS002G000082P03
    q11EdgeS002G000082P03LogArgument_exact q11EdgeS002G000082P03AtanArgument_exact q11EdgeS002G000082P03LogValue_exact q11EdgeS002G000082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G000082P03U = N3.frac (34735103194597119639) (19605895969301961250) := rfl
  have hBridge5 : q11EdgeS002G000082Y = N3.frac (2212043533750000) (15684716775441569) := rfl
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
  have hInt17 : 0 < (19605895969301961250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19605895969301961249 rfl
  have hInt18 : (0 : Int) * 19605895969301961250 ≤ (34735103194597119639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34735103194597119639 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G000082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15684716775441569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15684716775441568 rfl
  have hInt22 : (0 : Int) * 15684716775441569 ≤ (2212043533750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2212043533750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G000082P03LogValue.lo = N3.frac (1264611795783) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G000082P03LogValue.hi = N3.frac (1264611795789) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1264611795783 : Int) * (2199023255552 : Int) = (1264611795783 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P03LogValue.lo) = N3.frac (1264611795783) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1264611795789 : Int) * (2199023255552 : Int) = (1264611795789 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P03LogValue.hi) = N3.frac (1264611795789) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G000082P03AtanValue.lo = N3.frac (1639767440251) (1099511627776) := rfl
  have hBridge37 : q11EdgeS002G000082P03AtanValue.hi = N3.frac (1639767440253) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1264611795783 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-934411459769 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P03LogValue.lo) - (1 : Rat)) = N3.frac (-934411459769) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (19605895969301961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (43113821182428233480913551360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34735103194597119639 : Int) * (-934411459769 : Int) * (43113821182428233480913551360000 : Int) = (-32456878481290349835720728303391 : Int) * 19605895969301961250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P03LogValue.lo) - (1 : Rat))) = N3.frac (-32456878481290349835720728303391) (43113821182428233480913551360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2212043533750000 : Int) * (1639767440251 : Int) * (1077845529560705837022838784 : Int) = (226702310191313376685703125 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS002G000082Y * q11EdgeS002G000082P03AtanValue.lo) = N3.frac (226702310191313376685703125) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (43113821182428233480913551360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (43113821182428233480913551360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-32456878481290349835720728303391 : Int) * 1077845529560705837022838784 + (226702310191313376685703125 : Int) * 43113821182428233480913551360000) * (43113821182428233480913551360000 : Int) = (-23388786073637814768292603303391 : Int) * 43113821182428233480913551360000 * 1077845529560705837022838784 := rfl
  have hBridge57 : ((q11EdgeS002G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P03AtanValue.lo)) = N3.frac (-23388786073637814768292603303391) (43113821182428233480913551360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1264611795789 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-934411459763 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P03LogValue.hi) - (1 : Rat)) = N3.frac (-934411459763) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (19605895969301961250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (43113821182428233480913551360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34735103194597119639 : Int) * (-934411459763 : Int) * (43113821182428233480913551360000 : Int) = (-32456878481081939216553145585557 : Int) * 19605895969301961250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P03LogValue.hi) - (1 : Rat))) = N3.frac (-32456878481081939216553145585557) (43113821182428233480913551360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15684716775441569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2212043533750000 : Int) * (1639767440253 : Int) * (1077845529560705837022838784 : Int) = (226702310191589882127421875 : Int) * 15684716775441569 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS002G000082Y * q11EdgeS002G000082P03AtanValue.hi) = N3.frac (226702310191589882127421875) (1077845529560705837022838784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (43113821182428233480913551360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077845529560705837022838784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (43113821182428233480913551360000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-32456878481081939216553145585557 : Int) * 1077845529560705837022838784 + (226702310191589882127421875 : Int) * 43113821182428233480913551360000) * (43113821182428233480913551360000 : Int) = (-23388786073418343931456270585557 : Int) * 43113821182428233480913551360000 * 1077845529560705837022838784 := rfl
  have hBridge77 : ((q11EdgeS002G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P03AtanValue.hi)) = N3.frac (-23388786073418343931456270585557) (43113821182428233480913551360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (43113821182428233480913551360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-596473277995 : Int) * 43113821182428233480913551360000 ≤ (-23388786073637814768292603303391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43081800444742716543917132611584 rfl
  have hInt80 : (-23388786073637814768292603303391 : Int) * 1099511627776 < ((-596473277995 : Int)+1) * 43113821182428233480913551360000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32020737685516936996418748415 rfl
  have hBridge81 : (rdn ((q11EdgeS002G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P03AtanValue.lo))) = N3.frac (-596473277995) 1099511627776 := root129_rdn_cert (-596473277995 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (43113821182428233480913551360000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-596473277988 : Int)-1) * 43113821182428233480913551360000 < (-23388786073418343931456270585557 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25709610409450404342423269408767 rfl
  have hInt84 : (-23388786073418343931456270585557 : Int) * 1099511627776 ≤ (-596473277988 : Int) * 43113821182428233480913551360000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17404210772977829138490281951232 rfl
  have hBridge85 : (rup ((q11EdgeS002G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P03AtanValue.hi))) = N3.frac (-596473277988) 1099511627776 := root129_rup_cert (-596473277988 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G000082P03.g.lo = N3.frac (-596473277995) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-596473277995 : Int) * 1099511627776 = (-596473277995 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P03AtanValue.lo))) = q11EdgeS002G000082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G000082P03.g.hi = N3.frac (-149118319497) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-596473277988 : Int) * 274877906944 = (-149118319497 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G000082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G000082Y * q11EdgeS002G000082P03AtanValue.hi))) = q11EdgeS002G000082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G000082P03.l.lo = N3.frac (1264611795783) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1264611795783 : Int) * 2199023255552 = (1264611795783 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P03LogValue.lo) = q11EdgeS002G000082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G000082P03.l.hi = N3.frac (1264611795789) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1264611795789 : Int) * 2199023255552 = (1264611795789 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G000082P03LogValue.hi) = q11EdgeS002G000082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G000082P03.a.lo = N3.frac (1639767440251) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1639767440251 : Int) * 1099511627776 = (1639767440251 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS002G000082P03AtanValue.lo = q11EdgeS002G000082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G000082P03.a.hi = N3.frac (1639767440253) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1639767440253 : Int) * 1099511627776 = (1639767440253 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS002G000082P03AtanValue.hi = q11EdgeS002G000082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G000082P03_exact : edge (q11EdgeS002G000082X - pinnedEdge 3) q11EdgeS002G000082Y = q11EdgeS002G000082P03 := by
  rw [q11EdgeS002G000082P03U_exact]
  exact q11EdgeS002G000082P03AtU_exact

end Li2Lean.P0.Q11Data
end
