/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G016.Coordinates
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
def q11EdgeS000G016082P06U : Rat := ((7031078834918984033961 : Rat) / 5000800873831521445000)
def q11EdgeS000G016082P06LogArgument : Rat := ((49457068895145105985401280217623232401349521 : Rat) / 25008009379714108465839870883494888025000000)
def q11EdgeS000G016082P06AtanArgument : Rat := ((7031078834918984033961 : Rat) / 144911394650000000000)
theorem q11EdgeS000G016082P06U_exact : q11EdgeS000G016082X - pinnedEdge 6 = q11EdgeS000G016082P06U := by
  have hBridge1 : q11EdgeS000G016082X = N3.frac (12031879708750505478961) (5000800873831521445000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12031879708750505478961 : Int) * 32 - (32 : Int) * 5000800873831521445000) * (5000800873831521445000 : Int) = (7031078834918984033961 : Int) * 5000800873831521445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G016082X - pinnedEdge 6) = N3.frac (7031078834918984033961) (5000800873831521445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G016082P06U = N3.frac (7031078834918984033961) (5000800873831521445000) := rfl
  have hInt9 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7031078834918984033961 : Int) * 5000800873831521445000 = (7031078834918984033961 : Int) * 5000800873831521445000 := rfl
  have hBridge12 : (q11EdgeS000G016082X - pinnedEdge 6) = q11EdgeS000G016082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G016082P06LogArgument_exact : q11EdgeS000G016082P06U ^ 2 + q11EdgeS000G016082Y ^ 2 = q11EdgeS000G016082P06LogArgument := by
  have hBridge1 : q11EdgeS000G016082P06U = N3.frac (7031078834918984033961) (5000800873831521445000) := rfl
  have hInt2 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7031078834918984033961 : Int) * (7031078834918984033961 : Int) * (25008009379714108465839870883494888025000000 : Int) = (49436069582845697936778780217623232401349521 : Int) * 5000800873831521445000 * 5000800873831521445000 := rfl
  have hBridge6 : (q11EdgeS000G016082P06U * q11EdgeS000G016082P06U) = N3.frac (49436069582845697936778780217623232401349521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06U ^ 2) = (q11EdgeS000G016082P06U * q11EdgeS000G016082P06U) := pow_two q11EdgeS000G016082P06U
  have hBridge8 : (q11EdgeS000G016082P06U ^ 2) = N3.frac (49436069582845697936778780217623232401349521) (25008009379714108465839870883494888025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt10 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28982278930000000 : Int) * (28982278930000000 : Int) * (1000320375188564338633594835339795521 : Int) = (839972491976321944900000000000000 : Int) * 1000160174766304289 * 1000160174766304289 := rfl
  have hBridge14 : (q11EdgeS000G016082Y * q11EdgeS000G016082Y) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G016082Y ^ 2) = (q11EdgeS000G016082Y * q11EdgeS000G016082Y) := pow_two q11EdgeS000G016082Y
  have hBridge16 : (q11EdgeS000G016082Y ^ 2) = N3.frac (839972491976321944900000000000000) (1000320375188564338633594835339795521) := hBridge15.trans hBridge14
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1000320375188564338633594835339795521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((49436069582845697936778780217623232401349521 : Int) * 1000320375188564338633594835339795521 + (839972491976321944900000000000000 : Int) * 25008009379714108465839870883494888025000000) * (25008009379714108465839870883494888025000000 : Int) = (49457068895145105985401280217623232401349521 : Int) * 25008009379714108465839870883494888025000000 * 1000320375188564338633594835339795521 := rfl
  have hBridge21 : ((q11EdgeS000G016082P06U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = N3.frac (49457068895145105985401280217623232401349521) (25008009379714108465839870883494888025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G016082P06LogArgument = N3.frac (49457068895145105985401280217623232401349521) (25008009379714108465839870883494888025000000) := rfl
  have hInt23 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49457068895145105985401280217623232401349521 : Int) * 25008009379714108465839870883494888025000000 = (49457068895145105985401280217623232401349521 : Int) * 25008009379714108465839870883494888025000000 := rfl
  have hBridge26 : ((q11EdgeS000G016082P06U ^ 2) + (q11EdgeS000G016082Y ^ 2)) = q11EdgeS000G016082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G016082P06AtanArgument_exact : q11EdgeS000G016082P06U / q11EdgeS000G016082Y = q11EdgeS000G016082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G016082P06U = N3.frac (7031078834918984033961) (5000800873831521445000) := rfl
  have hBridge2 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
  have hInt3 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28982278930000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7031078834918984033961 : Int) * 1000160174766304289 * (144911394650000000000 : Int) = (7031078834918984033961 : Int) * 5000800873831521445000 * (28982278930000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G016082P06U / q11EdgeS000G016082Y) = N3.frac (7031078834918984033961) (144911394650000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G016082P06AtanArgument = N3.frac (7031078834918984033961) (144911394650000000000) := rfl
  have hInt10 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (7031078834918984033961 : Int) * 144911394650000000000 = (7031078834918984033961 : Int) * 144911394650000000000 := rfl
  have hBridge13 : (q11EdgeS000G016082P06U / q11EdgeS000G016082Y) = q11EdgeS000G016082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G016082P06LogK : Int := 1
def q11EdgeS000G016082P06LogDown : Rat := ((1087224126883 : Rat) / 1099511627776)
def q11EdgeS000G016082P06LogUp : Rat := ((271806031721 : Rat) / 274877906944)
def q11EdgeS000G016082P06LogY : Rat := ((-12287500893 : Rat) / 2186735754659)
theorem q11EdgeS000G016082P06LogK_exact : logRed q11EdgeS000G016082P06LogArgument = q11EdgeS000G016082P06LogK := by
  have hBridge1 : q11EdgeS000G016082P06LogArgument = N3.frac (49457068895145105985401280217623232401349521) (25008009379714108465839870883494888025000000) := rfl
  have hInt2 : (25008009379714108465839870883494888025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-10308251713647125159180137072820410041567119 : Int) * 49457068895145105985401280217623232401349521 + (20386105405250439197043768512029027217236212 : Int) * 25008009379714108465839870883494888025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G016082P06LogArgument.num = (49457068895145105985401280217623232401349521 : Int) ∧ q11EdgeS000G016082P06LogArgument.den = (25008009379714108465839870883494888025000000 : Nat) := N3.canonical hInt2 (-10308251713647125159180137072820410041567119) (20386105405250439197043768512029027217236212) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49457068895145105985401280217623232401349521 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (49457068895145105985401280217623232401349521 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 49457068895145105985401280217623232401349521 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25008009379714108465839870883494888025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25008009379714108465839870883494888025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25008009379714108465839870883494888025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50016018759428216931679741766989776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49457068895145105985401280217623232401349521 : Int) * 1 * (50016018759428216931679741766989776050000000 : Int) = (49457068895145105985401280217623232401349521 : Int) * 25008009379714108465839870883494888025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G016082P06LogArgument / pow2z (1 : Int)) = N3.frac (49457068895145105985401280217623232401349521) (50016018759428216931679741766989776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50016018759428216931679741766989776050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50016018759428216931679741766989776049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (49457068895145105985401280217623232401349521 : Int) * 3 ≤ (4 : Int) * 50016018759428216931679741766989776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 51692868352277549770515126415089406995951437 rfl
  have hBridge42 : (q11EdgeS000G016082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50016018759428216931679741766989776050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50016018759428216931679741766989776049999999 rfl
  have hInt45 : (2 : Int) * 50016018759428216931679741766989776050000000 ≤ (49457068895145105985401280217623232401349521 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48339169166578884092844357118890145104048563 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G016082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 144 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G016082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G016082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49457068895145105985401280217623232401349521 : Int) - (Nat.log2 25008009379714108465839870883494888025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G016082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G016082P06LogDown_exact : rdn (q11EdgeS000G016082P06LogArgument / pow2z q11EdgeS000G016082P06LogK) = q11EdgeS000G016082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G016082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P06LogArgument = N3.frac (49457068895145105985401280217623232401349521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50016018759428216931679741766989776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49457068895145105985401280217623232401349521 : Int) * 1 * (50016018759428216931679741766989776050000000 : Int) = (49457068895145105985401280217623232401349521 : Int) * 25008009379714108465839870883494888025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P06LogArgument / pow2z q11EdgeS000G016082P06LogK) = N3.frac (49457068895145105985401280217623232401349521) (50016018759428216931679741766989776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50016018759428216931679741766989776050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1087224126883 : Int) * 50016018759428216931679741766989776050000000 ≤ (49457068895145105985401280217623232401349521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47681367869577599438860882333602621677895296 rfl
  have hInt18 : (49457068895145105985401280217623232401349521 : Int) * 1099511627776 < ((1087224126883 : Int)+1) * 50016018759428216931679741766989776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2334650889850617492818859433387154372104703 rfl
  have hBridge19 : (rdn (q11EdgeS000G016082P06LogArgument / pow2z q11EdgeS000G016082P06LogK)) = N3.frac (1087224126883) 1099511627776 := root129_rdn_cert (1087224126883 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P06LogDown = N3.frac (1087224126883) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087224126883 : Int) * 1099511627776 = (1087224126883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G016082P06LogArgument / pow2z q11EdgeS000G016082P06LogK)) = q11EdgeS000G016082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P06LogUp_exact : rup (q11EdgeS000G016082P06LogArgument / pow2z q11EdgeS000G016082P06LogK) = q11EdgeS000G016082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G016082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G016082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G016082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P06LogArgument = N3.frac (49457068895145105985401280217623232401349521) (25008009379714108465839870883494888025000000) := rfl
  have hInt10 : (25008009379714108465839870883494888025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50016018759428216931679741766989776050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (49457068895145105985401280217623232401349521 : Int) * 1 * (50016018759428216931679741766989776050000000 : Int) = (49457068895145105985401280217623232401349521 : Int) * 25008009379714108465839870883494888025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P06LogArgument / pow2z q11EdgeS000G016082P06LogK) = N3.frac (49457068895145105985401280217623232401349521) (50016018759428216931679741766989776050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50016018759428216931679741766989776050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1087224126884 : Int)-1) * 50016018759428216931679741766989776050000000 < (49457068895145105985401280217623232401349521 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 47681367869577599438860882333602621677895295 rfl
  have hInt18 : (49457068895145105985401280217623232401349521 : Int) * 1099511627776 ≤ (1087224126884 : Int) * 50016018759428216931679741766989776050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2334650889850617492818859433387154372104704 rfl
  have hBridge19 : (rup (q11EdgeS000G016082P06LogArgument / pow2z q11EdgeS000G016082P06LogK)) = N3.frac (1087224126884) 1099511627776 := root129_rup_cert (1087224126884 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G016082P06LogUp = N3.frac (271806031721) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1087224126884 : Int) * 274877906944 = (271806031721 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G016082P06LogArgument / pow2z q11EdgeS000G016082P06LogK)) = q11EdgeS000G016082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G016082P06LogY_exact : logCoordinate q11EdgeS000G016082P06LogDown = q11EdgeS000G016082P06LogY := by
  have hBridge1 : q11EdgeS000G016082P06LogDown = N3.frac (1087224126883) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1087224126883 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12287500893 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G016082P06LogDown - (1 : Rat)) = N3.frac (-12287500893) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1087224126883 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186735754659 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G016082P06LogDown + (1 : Rat)) = N3.frac (2186735754659) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12287500893 : Int) * 1099511627776 * (2186735754659 : Int) = (-12287500893 : Int) * 1099511627776 * (2186735754659 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G016082P06LogDown - (1 : Rat)) / (q11EdgeS000G016082P06LogDown + (1 : Rat))) = N3.frac (-12287500893) (2186735754659) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G016082P06LogDown = ((q11EdgeS000G016082P06LogDown - (1 : Rat)) / (q11EdgeS000G016082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G016082P06LogDown = N3.frac (-12287500893) (2186735754659) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hInt23 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12287500893 : Int) * 2186735754659 = (-12287500893 : Int) * 2186735754659 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G016082P06LogDown = q11EdgeS000G016082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G016082P06LogH0 : Rat := ((962561219974416764237232006951842824695024203810445328510369906531726951058484348635004191021829462564438139714780385404027372 : Rat) / 962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385)
def q11EdgeS000G016082P06LogH1 : Rat := ((201297974686513743756252557913943571126989606457761381069498218164488041619502712282550796122143329089 : Rat) / 603882483480909400486128081300145958120630967082793791840861960474475343636636921454332443246700166755)
def q11EdgeS000G016082P06LogH2 : Rat := ((8419345972198050809483132448869430906384526858852618660573210265326083067232 : Rat) / 42095780446822575339889491386584370471030146562974877833527827554190913125785)
def q11EdgeS000G016082P06LogH3 : Rat := ((251529295685034884538323010278371834576932684207335 : Rat) / 1760661830638884570872027515483315300363506252523997)
def q11EdgeS000G016082P06LogH4 : Rat := ((52601304711848487924446132 : Rat) / 473399512809702557780421819)
def q11EdgeS000G016082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P06LogP1 : Rat := ((150982678195475797449 : Rat) / 4781813260704066240206281)
def q11EdgeS000G016082P06LogP2 : Rat := ((22795769115078602804281964232322474907601 : Rat) / 22865738060245254167169188512770328576149431850961)
def q11EdgeS000G016082P06LogP3 : Rat := ((3441766272520278778122075760380006051298732419366598066509849 : Rat) / 109339689472266429454258419185933429794883497566168513853319032608288086041)
def q11EdgeS000G016082P06LogP4 : Rat := ((519647089547971505981412558398263705212762720834453361629833963920896273487575201 : Rat) / 522841977039748398689288382078048448589290880591163456139274424653225405746005992601153630516623521)
def q11EdgeS000G016082P06LogP5 : Rat := ((78457709296436976662208329361847337987589355283610414272508514146722871978276397388164436808831462249 : Rat) / 2500132699061399824912600156861682965262099481287439299981767794514273796354757030347615145852384921605635411982630656535401)
def q11EdgeS000G016082P06LogP6 : Rat := ((11845755074658133885426553708373517599914521293934809944760284533432957135604079491818387157745412300558221670964014002801 : Rat) / 11955167693891650266373690948317232927554238073441120936151163888315159284556013252344666915270035144442364550433256464442679951292060243423019053681)
theorem q11EdgeS000G016082P06LogH6_exact : hsum (q11EdgeS000G016082P06LogY ^ 2) 6 0 = q11EdgeS000G016082P06LogH6 := by
  have hBridge1 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hInt2 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12287500893 : Int) * (-12287500893 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 2186735754659 * 2186735754659 := rfl
  have hBridge6 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06LogY ^ 2) = (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) := pow_two q11EdgeS000G016082P06LogY
  have hBridge8 : (q11EdgeS000G016082P06LogY ^ 2) = N3.frac (150982678195475797449) (4781813260704066240206281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G016082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G016082P06LogH5_exact : hsum (q11EdgeS000G016082P06LogY ^ 2) 5 1 = q11EdgeS000G016082P06LogH5 := by
  have hBridge1 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hInt2 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12287500893 : Int) * (-12287500893 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 2186735754659 * 2186735754659 := rfl
  have hBridge6 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06LogY ^ 2) = (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) := pow_two q11EdgeS000G016082P06LogY
  have hBridge8 : (q11EdgeS000G016082P06LogY ^ 2) = N3.frac (150982678195475797449) (4781813260704066240206281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150982678195475797449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4781813260704066240206281 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH6)) = q11EdgeS000G016082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P06LogY ^ 2) 5 0 q11EdgeS000G016082P06LogH6 q11EdgeS000G016082P06LogH5 q11EdgeS000G016082P06LogH6_exact hBridge32
theorem q11EdgeS000G016082P06LogH4_exact : hsum (q11EdgeS000G016082P06LogY ^ 2) 4 2 = q11EdgeS000G016082P06LogH4 := by
  have hBridge1 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hInt2 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12287500893 : Int) * (-12287500893 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 2186735754659 * 2186735754659 := rfl
  have hBridge6 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06LogY ^ 2) = (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) := pow_two q11EdgeS000G016082P06LogY
  have hBridge8 : (q11EdgeS000G016082P06LogY ^ 2) = N3.frac (150982678195475797449) (4781813260704066240206281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P06LogH4 = N3.frac (52601304711848487924446132) (473399512809702557780421819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52599945867744728642269091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150982678195475797449 : Int) * (1 : Int) * (52599945867744728642269091 : Int) = (150982678195475797449 : Int) * 4781813260704066240206281 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH5) = N3.frac (150982678195475797449) (52599945867744728642269091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52599945867744728642269091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473399512809702557780421819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52599945867744728642269091 + (150982678195475797449 : Int) * 9) * (473399512809702557780421819 : Int) = (52601304711848487924446132 : Int) * 9 * 52599945867744728642269091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH5)) = N3.frac (52601304711848487924446132) (473399512809702557780421819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473399512809702557780421819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473399512809702557780421819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52601304711848487924446132 : Int) * 473399512809702557780421819 = (52601304711848487924446132 : Int) * 473399512809702557780421819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH5)) = q11EdgeS000G016082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P06LogY ^ 2) 4 1 q11EdgeS000G016082P06LogH5 q11EdgeS000G016082P06LogH4 q11EdgeS000G016082P06LogH5_exact hBridge32
theorem q11EdgeS000G016082P06LogH3_exact : hsum (q11EdgeS000G016082P06LogY ^ 2) 3 3 = q11EdgeS000G016082P06LogH3 := by
  have hBridge1 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hInt2 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12287500893 : Int) * (-12287500893 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 2186735754659 * 2186735754659 := rfl
  have hBridge6 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06LogY ^ 2) = (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) := pow_two q11EdgeS000G016082P06LogY
  have hBridge8 : (q11EdgeS000G016082P06LogY ^ 2) = N3.frac (150982678195475797449) (4781813260704066240206281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P06LogH3 = N3.frac (251529295685034884538323010278371834576932684207335) (1760661830638884570872027515483315300363506252523997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P06LogH4 = N3.frac (52601304711848487924446132) (473399512809702557780421819) := rfl
  have hInt19 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473399512809702557780421819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251523118662697795838861073640473614337643750360571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150982678195475797449 : Int) * (52601304711848487924446132 : Int) * (251523118662697795838861073640473614337643750360571 : Int) = (882431762441242780276662556888605612704835252 : Int) * 4781813260704066240206281 * 473399512809702557780421819 := rfl
  have hBridge23 : ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH4) = N3.frac (882431762441242780276662556888605612704835252) (251523118662697795838861073640473614337643750360571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251523118662697795838861073640473614337643750360571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1760661830638884570872027515483315300363506252523997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251523118662697795838861073640473614337643750360571 + (882431762441242780276662556888605612704835252 : Int) * 7) * (1760661830638884570872027515483315300363506252523997 : Int) = (251529295685034884538323010278371834576932684207335 : Int) * 7 * 251523118662697795838861073640473614337643750360571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH4)) = N3.frac (251529295685034884538323010278371834576932684207335) (1760661830638884570872027515483315300363506252523997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1760661830638884570872027515483315300363506252523997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1760661830638884570872027515483315300363506252523997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251529295685034884538323010278371834576932684207335 : Int) * 1760661830638884570872027515483315300363506252523997 = (251529295685034884538323010278371834576932684207335 : Int) * 1760661830638884570872027515483315300363506252523997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH4)) = q11EdgeS000G016082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P06LogY ^ 2) 3 2 q11EdgeS000G016082P06LogH4 q11EdgeS000G016082P06LogH3 q11EdgeS000G016082P06LogH4_exact hBridge32
theorem q11EdgeS000G016082P06LogH2_exact : hsum (q11EdgeS000G016082P06LogY ^ 2) 2 4 = q11EdgeS000G016082P06LogH2 := by
  have hBridge1 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hInt2 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12287500893 : Int) * (-12287500893 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 2186735754659 * 2186735754659 := rfl
  have hBridge6 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06LogY ^ 2) = (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) := pow_two q11EdgeS000G016082P06LogY
  have hBridge8 : (q11EdgeS000G016082P06LogY ^ 2) = N3.frac (150982678195475797449) (4781813260704066240206281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P06LogH2 = N3.frac (8419345972198050809483132448869430906384526858852618660573210265326083067232) (42095780446822575339889491386584370471030146562974877833527827554190913125785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P06LogH3 = N3.frac (251529295685034884538323010278371834576932684207335) (1760661830638884570872027515483315300363506252523997) := rfl
  have hInt19 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1760661830638884570872027515483315300363506252523997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8419156089364515067977898277316874094206029312594975566705565510838182625157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150982678195475797449 : Int) * (251529295685034884538323010278371834576932684207335 : Int) * (8419156089364515067977898277316874094206029312594975566705565510838182625157 : Int) = (37976566707148301046834310511362435699509251528618773528950897580088415 : Int) * 4781813260704066240206281 * 1760661830638884570872027515483315300363506252523997 := rfl
  have hBridge23 : ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH3) = N3.frac (37976566707148301046834310511362435699509251528618773528950897580088415) (8419156089364515067977898277316874094206029312594975566705565510838182625157) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8419156089364515067977898277316874094206029312594975566705565510838182625157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42095780446822575339889491386584370471030146562974877833527827554190913125785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8419156089364515067977898277316874094206029312594975566705565510838182625157 + (37976566707148301046834310511362435699509251528618773528950897580088415 : Int) * 5) * (42095780446822575339889491386584370471030146562974877833527827554190913125785 : Int) = (8419345972198050809483132448869430906384526858852618660573210265326083067232 : Int) * 5 * 8419156089364515067977898277316874094206029312594975566705565510838182625157 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH3)) = N3.frac (8419345972198050809483132448869430906384526858852618660573210265326083067232) (42095780446822575339889491386584370471030146562974877833527827554190913125785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42095780446822575339889491386584370471030146562974877833527827554190913125785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42095780446822575339889491386584370471030146562974877833527827554190913125785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8419345972198050809483132448869430906384526858852618660573210265326083067232 : Int) * 42095780446822575339889491386584370471030146562974877833527827554190913125785 = (8419345972198050809483132448869430906384526858852618660573210265326083067232 : Int) * 42095780446822575339889491386584370471030146562974877833527827554190913125785 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH3)) = q11EdgeS000G016082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P06LogY ^ 2) 2 3 q11EdgeS000G016082P06LogH3 q11EdgeS000G016082P06LogH2 q11EdgeS000G016082P06LogH3_exact hBridge32
theorem q11EdgeS000G016082P06LogH1_exact : hsum (q11EdgeS000G016082P06LogY ^ 2) 1 5 = q11EdgeS000G016082P06LogH1 := by
  have hBridge1 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hInt2 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12287500893 : Int) * (-12287500893 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 2186735754659 * 2186735754659 := rfl
  have hBridge6 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06LogY ^ 2) = (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) := pow_two q11EdgeS000G016082P06LogY
  have hBridge8 : (q11EdgeS000G016082P06LogY ^ 2) = N3.frac (150982678195475797449) (4781813260704066240206281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P06LogH1 = N3.frac (201297974686513743756252557913943571126989606457761381069498218164488041619502712282550796122143329089) (603882483480909400486128081300145958120630967082793791840861960474475343636636921454332443246700166755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P06LogH2 = N3.frac (8419345972198050809483132448869430906384526858852618660573210265326083067232) (42095780446822575339889491386584370471030146562974877833527827554190913125785) := rfl
  have hInt19 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42095780446822575339889491386584370471030146562974877833527827554190913125785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (201294161160303133495376027100048652706876989027597930613620653491491781212212307151444147748900055585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150982678195475797449 : Int) * (8419345972198050809483132448869430906384526858852618660573210265326083067232 : Int) * (201294161160303133495376027100048652706876989027597930613620653491491781212212307151444147748900055585 : Int) = (1271175403536753625510271298306140037539143387816818625854890998753469096801710368882791081091168 : Int) * 4781813260704066240206281 * 42095780446822575339889491386584370471030146562974877833527827554190913125785 := rfl
  have hBridge23 : ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH2) = N3.frac (1271175403536753625510271298306140037539143387816818625854890998753469096801710368882791081091168) (201294161160303133495376027100048652706876989027597930613620653491491781212212307151444147748900055585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (201294161160303133495376027100048652706876989027597930613620653491491781212212307151444147748900055585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (603882483480909400486128081300145958120630967082793791840861960474475343636636921454332443246700166755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 201294161160303133495376027100048652706876989027597930613620653491491781212212307151444147748900055585 + (1271175403536753625510271298306140037539143387816818625854890998753469096801710368882791081091168 : Int) * 3) * (603882483480909400486128081300145958120630967082793791840861960474475343636636921454332443246700166755 : Int) = (201297974686513743756252557913943571126989606457761381069498218164488041619502712282550796122143329089 : Int) * 3 * 201294161160303133495376027100048652706876989027597930613620653491491781212212307151444147748900055585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH2)) = N3.frac (201297974686513743756252557913943571126989606457761381069498218164488041619502712282550796122143329089) (603882483480909400486128081300145958120630967082793791840861960474475343636636921454332443246700166755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (603882483480909400486128081300145958120630967082793791840861960474475343636636921454332443246700166755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (603882483480909400486128081300145958120630967082793791840861960474475343636636921454332443246700166755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201297974686513743756252557913943571126989606457761381069498218164488041619502712282550796122143329089 : Int) * 603882483480909400486128081300145958120630967082793791840861960474475343636636921454332443246700166755 = (201297974686513743756252557913943571126989606457761381069498218164488041619502712282550796122143329089 : Int) * 603882483480909400486128081300145958120630967082793791840861960474475343636636921454332443246700166755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH2)) = q11EdgeS000G016082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P06LogY ^ 2) 1 4 q11EdgeS000G016082P06LogH2 q11EdgeS000G016082P06LogH1 q11EdgeS000G016082P06LogH2_exact hBridge32
theorem q11EdgeS000G016082P06LogH0_exact : hsum (q11EdgeS000G016082P06LogY ^ 2) 0 6 = q11EdgeS000G016082P06LogH0 := by
  have hBridge1 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hInt2 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12287500893 : Int) * (-12287500893 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 2186735754659 * 2186735754659 := rfl
  have hBridge6 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06LogY ^ 2) = (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) := pow_two q11EdgeS000G016082P06LogY
  have hBridge8 : (q11EdgeS000G016082P06LogY ^ 2) = N3.frac (150982678195475797449) (4781813260704066240206281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G016082P06LogH0 = N3.frac (962561219974416764237232006951842824695024203810445328510369906531726951058484348635004191021829462564438139714780385404027372) (962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G016082P06LogH1 = N3.frac (201297974686513743756252557913943571126989606457761381069498218164488041619502712282550796122143329089) (603882483480909400486128081300145958120630967082793791840861960474475343636636921454332443246700166755) := rfl
  have hInt19 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (603882483480909400486128081300145958120630967082793791840861960474475343636636921454332443246700166755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (150982678195475797449 : Int) * (201297974686513743756252557913943571126989606457761381069498218164488041619502712282550796122143329089 : Int) * (962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385 : Int) = (10130835777831645880946560094883069115903514781198017389305643731539461902891951172359868661267746268506101467582637897987 : Int) * 4781813260704066240206281 * 603882483480909400486128081300145958120630967082793791840861960474475343636636921454332443246700166755 := rfl
  have hBridge23 : ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH1) = N3.frac (10130835777831645880946560094883069115903514781198017389305643731539461902891951172359868661267746268506101467582637897987) (962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385 + (10130835777831645880946560094883069115903514781198017389305643731539461902891951172359868661267746268506101467582637897987 : Int) * 1) * (962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385 : Int) = (962561219974416764237232006951842824695024203810445328510369906531726951058484348635004191021829462564438139714780385404027372 : Int) * 1 * 962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH1)) = N3.frac (962561219974416764237232006951842824695024203810445328510369906531726951058484348635004191021829462564438139714780385404027372) (962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (962561219974416764237232006951842824695024203810445328510369906531726951058484348635004191021829462564438139714780385404027372 : Int) * 962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385 = (962561219974416764237232006951842824695024203810445328510369906531726951058484348635004191021829462564438139714780385404027372 : Int) * 962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G016082P06LogY ^ 2) * q11EdgeS000G016082P06LogH1)) = q11EdgeS000G016082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G016082P06LogY ^ 2) 0 5 q11EdgeS000G016082P06LogH1 q11EdgeS000G016082P06LogH0 q11EdgeS000G016082P06LogH1_exact hBridge32
theorem q11EdgeS000G016082P06LogP0_exact : (q11EdgeS000G016082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P06LogP0 := by
  have hBridge1 : q11EdgeS000G016082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G016082P06LogP1_exact : (q11EdgeS000G016082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P06LogP1 := by
  have hBridge1 : q11EdgeS000G016082P06LogP1 = N3.frac (150982678195475797449) (4781813260704066240206281) := rfl
  have hBridge2 : q11EdgeS000G016082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hInt4 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12287500893 : Int) * (-12287500893 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 2186735754659 * 2186735754659 := rfl
  have hBridge8 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P06LogY ^ 2) = (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) := pow_two q11EdgeS000G016082P06LogY
  have hBridge10 : (q11EdgeS000G016082P06LogY ^ 2) = N3.frac (150982678195475797449) (4781813260704066240206281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (150982678195475797449 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 1 * 4781813260704066240206281 := rfl
  have hBridge15 : (q11EdgeS000G016082P06LogP0 * (q11EdgeS000G016082P06LogY ^ 2)) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (150982678195475797449 : Int) * 4781813260704066240206281 = (150982678195475797449 : Int) * 4781813260704066240206281 := rfl
  have hBridge19 : (q11EdgeS000G016082P06LogP0 * (q11EdgeS000G016082P06LogY ^ 2)) = q11EdgeS000G016082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P06LogY ^ 2) 0 q11EdgeS000G016082P06LogP0 q11EdgeS000G016082P06LogP1 q11EdgeS000G016082P06LogP0_exact hBridge19
theorem q11EdgeS000G016082P06LogP2_exact : (q11EdgeS000G016082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P06LogP2 := by
  have hBridge1 : q11EdgeS000G016082P06LogP2 = N3.frac (22795769115078602804281964232322474907601) (22865738060245254167169188512770328576149431850961) := rfl
  have hBridge2 : q11EdgeS000G016082P06LogP1 = N3.frac (150982678195475797449) (4781813260704066240206281) := rfl
  have hBridge3 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hInt4 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12287500893 : Int) * (-12287500893 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 2186735754659 * 2186735754659 := rfl
  have hBridge8 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P06LogY ^ 2) = (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) := pow_two q11EdgeS000G016082P06LogY
  have hBridge10 : (q11EdgeS000G016082P06LogY ^ 2) = N3.frac (150982678195475797449) (4781813260704066240206281) := hBridge9.trans hBridge8
  have hInt11 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22865738060245254167169188512770328576149431850961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (150982678195475797449 : Int) * (150982678195475797449 : Int) * (22865738060245254167169188512770328576149431850961 : Int) = (22795769115078602804281964232322474907601 : Int) * 4781813260704066240206281 * 4781813260704066240206281 := rfl
  have hBridge15 : (q11EdgeS000G016082P06LogP1 * (q11EdgeS000G016082P06LogY ^ 2)) = N3.frac (22795769115078602804281964232322474907601) (22865738060245254167169188512770328576149431850961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22865738060245254167169188512770328576149431850961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22865738060245254167169188512770328576149431850961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22795769115078602804281964232322474907601 : Int) * 22865738060245254167169188512770328576149431850961 = (22795769115078602804281964232322474907601 : Int) * 22865738060245254167169188512770328576149431850961 := rfl
  have hBridge19 : (q11EdgeS000G016082P06LogP1 * (q11EdgeS000G016082P06LogY ^ 2)) = q11EdgeS000G016082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P06LogY ^ 2) 1 q11EdgeS000G016082P06LogP1 q11EdgeS000G016082P06LogP2 q11EdgeS000G016082P06LogP1_exact hBridge19
theorem q11EdgeS000G016082P06LogP3_exact : (q11EdgeS000G016082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P06LogP3 := by
  have hBridge1 : q11EdgeS000G016082P06LogP3 = N3.frac (3441766272520278778122075760380006051298732419366598066509849) (109339689472266429454258419185933429794883497566168513853319032608288086041) := rfl
  have hBridge2 : q11EdgeS000G016082P06LogP2 = N3.frac (22795769115078602804281964232322474907601) (22865738060245254167169188512770328576149431850961) := rfl
  have hBridge3 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hInt4 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12287500893 : Int) * (-12287500893 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 2186735754659 * 2186735754659 := rfl
  have hBridge8 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P06LogY ^ 2) = (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) := pow_two q11EdgeS000G016082P06LogY
  have hBridge10 : (q11EdgeS000G016082P06LogY ^ 2) = N3.frac (150982678195475797449) (4781813260704066240206281) := hBridge9.trans hBridge8
  have hInt11 : (22865738060245254167169188512770328576149431850961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109339689472266429454258419185933429794883497566168513853319032608288086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22795769115078602804281964232322474907601 : Int) * (150982678195475797449 : Int) * (109339689472266429454258419185933429794883497566168513853319032608288086041 : Int) = (3441766272520278778122075760380006051298732419366598066509849 : Int) * 22865738060245254167169188512770328576149431850961 * 4781813260704066240206281 := rfl
  have hBridge15 : (q11EdgeS000G016082P06LogP2 * (q11EdgeS000G016082P06LogY ^ 2)) = N3.frac (3441766272520278778122075760380006051298732419366598066509849) (109339689472266429454258419185933429794883497566168513853319032608288086041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109339689472266429454258419185933429794883497566168513853319032608288086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109339689472266429454258419185933429794883497566168513853319032608288086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3441766272520278778122075760380006051298732419366598066509849 : Int) * 109339689472266429454258419185933429794883497566168513853319032608288086041 = (3441766272520278778122075760380006051298732419366598066509849 : Int) * 109339689472266429454258419185933429794883497566168513853319032608288086041 := rfl
  have hBridge19 : (q11EdgeS000G016082P06LogP2 * (q11EdgeS000G016082P06LogY ^ 2)) = q11EdgeS000G016082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P06LogY ^ 2) 2 q11EdgeS000G016082P06LogP2 q11EdgeS000G016082P06LogP3 q11EdgeS000G016082P06LogP2_exact hBridge19
theorem q11EdgeS000G016082P06LogP4_exact : (q11EdgeS000G016082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P06LogP4 := by
  have hBridge1 : q11EdgeS000G016082P06LogP4 = N3.frac (519647089547971505981412558398263705212762720834453361629833963920896273487575201) (522841977039748398689288382078048448589290880591163456139274424653225405746005992601153630516623521) := rfl
  have hBridge2 : q11EdgeS000G016082P06LogP3 = N3.frac (3441766272520278778122075760380006051298732419366598066509849) (109339689472266429454258419185933429794883497566168513853319032608288086041) := rfl
  have hBridge3 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hInt4 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12287500893 : Int) * (-12287500893 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 2186735754659 * 2186735754659 := rfl
  have hBridge8 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P06LogY ^ 2) = (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) := pow_two q11EdgeS000G016082P06LogY
  have hBridge10 : (q11EdgeS000G016082P06LogY ^ 2) = N3.frac (150982678195475797449) (4781813260704066240206281) := hBridge9.trans hBridge8
  have hInt11 : (109339689472266429454258419185933429794883497566168513853319032608288086041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (522841977039748398689288382078048448589290880591163456139274424653225405746005992601153630516623521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3441766272520278778122075760380006051298732419366598066509849 : Int) * (150982678195475797449 : Int) * (522841977039748398689288382078048448589290880591163456139274424653225405746005992601153630516623521 : Int) = (519647089547971505981412558398263705212762720834453361629833963920896273487575201 : Int) * 109339689472266429454258419185933429794883497566168513853319032608288086041 * 4781813260704066240206281 := rfl
  have hBridge15 : (q11EdgeS000G016082P06LogP3 * (q11EdgeS000G016082P06LogY ^ 2)) = N3.frac (519647089547971505981412558398263705212762720834453361629833963920896273487575201) (522841977039748398689288382078048448589290880591163456139274424653225405746005992601153630516623521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (522841977039748398689288382078048448589290880591163456139274424653225405746005992601153630516623521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (522841977039748398689288382078048448589290880591163456139274424653225405746005992601153630516623521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (519647089547971505981412558398263705212762720834453361629833963920896273487575201 : Int) * 522841977039748398689288382078048448589290880591163456139274424653225405746005992601153630516623521 = (519647089547971505981412558398263705212762720834453361629833963920896273487575201 : Int) * 522841977039748398689288382078048448589290880591163456139274424653225405746005992601153630516623521 := rfl
  have hBridge19 : (q11EdgeS000G016082P06LogP3 * (q11EdgeS000G016082P06LogY ^ 2)) = q11EdgeS000G016082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P06LogY ^ 2) 3 q11EdgeS000G016082P06LogP3 q11EdgeS000G016082P06LogP4 q11EdgeS000G016082P06LogP3_exact hBridge19
theorem q11EdgeS000G016082P06LogP5_exact : (q11EdgeS000G016082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P06LogP5 := by
  have hBridge1 : q11EdgeS000G016082P06LogP5 = N3.frac (78457709296436976662208329361847337987589355283610414272508514146722871978276397388164436808831462249) (2500132699061399824912600156861682965262099481287439299981767794514273796354757030347615145852384921605635411982630656535401) := rfl
  have hBridge2 : q11EdgeS000G016082P06LogP4 = N3.frac (519647089547971505981412558398263705212762720834453361629833963920896273487575201) (522841977039748398689288382078048448589290880591163456139274424653225405746005992601153630516623521) := rfl
  have hBridge3 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hInt4 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12287500893 : Int) * (-12287500893 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 2186735754659 * 2186735754659 := rfl
  have hBridge8 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P06LogY ^ 2) = (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) := pow_two q11EdgeS000G016082P06LogY
  have hBridge10 : (q11EdgeS000G016082P06LogY ^ 2) = N3.frac (150982678195475797449) (4781813260704066240206281) := hBridge9.trans hBridge8
  have hInt11 : (522841977039748398689288382078048448589290880591163456139274424653225405746005992601153630516623521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2500132699061399824912600156861682965262099481287439299981767794514273796354757030347615145852384921605635411982630656535401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (519647089547971505981412558398263705212762720834453361629833963920896273487575201 : Int) * (150982678195475797449 : Int) * (2500132699061399824912600156861682965262099481287439299981767794514273796354757030347615145852384921605635411982630656535401 : Int) = (78457709296436976662208329361847337987589355283610414272508514146722871978276397388164436808831462249 : Int) * 522841977039748398689288382078048448589290880591163456139274424653225405746005992601153630516623521 * 4781813260704066240206281 := rfl
  have hBridge15 : (q11EdgeS000G016082P06LogP4 * (q11EdgeS000G016082P06LogY ^ 2)) = N3.frac (78457709296436976662208329361847337987589355283610414272508514146722871978276397388164436808831462249) (2500132699061399824912600156861682965262099481287439299981767794514273796354757030347615145852384921605635411982630656535401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2500132699061399824912600156861682965262099481287439299981767794514273796354757030347615145852384921605635411982630656535401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2500132699061399824912600156861682965262099481287439299981767794514273796354757030347615145852384921605635411982630656535401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78457709296436976662208329361847337987589355283610414272508514146722871978276397388164436808831462249 : Int) * 2500132699061399824912600156861682965262099481287439299981767794514273796354757030347615145852384921605635411982630656535401 = (78457709296436976662208329361847337987589355283610414272508514146722871978276397388164436808831462249 : Int) * 2500132699061399824912600156861682965262099481287439299981767794514273796354757030347615145852384921605635411982630656535401 := rfl
  have hBridge19 : (q11EdgeS000G016082P06LogP4 * (q11EdgeS000G016082P06LogY ^ 2)) = q11EdgeS000G016082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P06LogY ^ 2) 4 q11EdgeS000G016082P06LogP4 q11EdgeS000G016082P06LogP5 q11EdgeS000G016082P06LogP4_exact hBridge19
theorem q11EdgeS000G016082P06LogP6_exact : (q11EdgeS000G016082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P06LogP6 := by
  have hBridge1 : q11EdgeS000G016082P06LogP6 = N3.frac (11845755074658133885426553708373517599914521293934809944760284533432957135604079491818387157745412300558221670964014002801) (11955167693891650266373690948317232927554238073441120936151163888315159284556013252344666915270035144442364550433256464442679951292060243423019053681) := rfl
  have hBridge2 : q11EdgeS000G016082P06LogP5 = N3.frac (78457709296436976662208329361847337987589355283610414272508514146722871978276397388164436808831462249) (2500132699061399824912600156861682965262099481287439299981767794514273796354757030347615145852384921605635411982630656535401) := rfl
  have hBridge3 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hInt4 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12287500893 : Int) * (-12287500893 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 2186735754659 * 2186735754659 := rfl
  have hBridge8 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P06LogY ^ 2) = (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) := pow_two q11EdgeS000G016082P06LogY
  have hBridge10 : (q11EdgeS000G016082P06LogY ^ 2) = N3.frac (150982678195475797449) (4781813260704066240206281) := hBridge9.trans hBridge8
  have hInt11 : (2500132699061399824912600156861682965262099481287439299981767794514273796354757030347615145852384921605635411982630656535401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11955167693891650266373690948317232927554238073441120936151163888315159284556013252344666915270035144442364550433256464442679951292060243423019053681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78457709296436976662208329361847337987589355283610414272508514146722871978276397388164436808831462249 : Int) * (150982678195475797449 : Int) * (11955167693891650266373690948317232927554238073441120936151163888315159284556013252344666915270035144442364550433256464442679951292060243423019053681 : Int) = (11845755074658133885426553708373517599914521293934809944760284533432957135604079491818387157745412300558221670964014002801 : Int) * 2500132699061399824912600156861682965262099481287439299981767794514273796354757030347615145852384921605635411982630656535401 * 4781813260704066240206281 := rfl
  have hBridge15 : (q11EdgeS000G016082P06LogP5 * (q11EdgeS000G016082P06LogY ^ 2)) = N3.frac (11845755074658133885426553708373517599914521293934809944760284533432957135604079491818387157745412300558221670964014002801) (11955167693891650266373690948317232927554238073441120936151163888315159284556013252344666915270035144442364550433256464442679951292060243423019053681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11955167693891650266373690948317232927554238073441120936151163888315159284556013252344666915270035144442364550433256464442679951292060243423019053681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11955167693891650266373690948317232927554238073441120936151163888315159284556013252344666915270035144442364550433256464442679951292060243423019053681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11845755074658133885426553708373517599914521293934809944760284533432957135604079491818387157745412300558221670964014002801 : Int) * 11955167693891650266373690948317232927554238073441120936151163888315159284556013252344666915270035144442364550433256464442679951292060243423019053681 = (11845755074658133885426553708373517599914521293934809944760284533432957135604079491818387157745412300558221670964014002801 : Int) * 11955167693891650266373690948317232927554238073441120936151163888315159284556013252344666915270035144442364550433256464442679951292060243423019053681 := rfl
  have hBridge19 : (q11EdgeS000G016082P06LogP5 * (q11EdgeS000G016082P06LogY ^ 2)) = q11EdgeS000G016082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P06LogY ^ 2) 5 q11EdgeS000G016082P06LogP5 q11EdgeS000G016082P06LogP6 q11EdgeS000G016082P06LogP5_exact hBridge19
def q11EdgeS000G016082P06LogPositive : QI := ⟨((749766709065 : Rat) / 1099511627776), ((749766709067 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G016082P06LogPositive_exact : logPos q11EdgeS000G016082P06LogArgument q11EdgeS000G016082P06LogK = q11EdgeS000G016082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G016082P06LogArgument q11EdgeS000G016082P06LogK q11EdgeS000G016082P06LogDown q11EdgeS000G016082P06LogUp q11EdgeS000G016082P06LogY q11EdgeS000G016082P06LogH0 q11EdgeS000G016082P06LogP6 q11EdgeS000G016082P06LogPositive
    q11EdgeS000G016082P06LogDown_exact q11EdgeS000G016082P06LogUp_exact q11EdgeS000G016082P06LogY_exact q11EdgeS000G016082P06LogH0_exact q11EdgeS000G016082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P06LogDown = N3.frac (1087224126883) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G016082P06LogUp = N3.frac (271806031721) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G016082P06LogY = N3.frac (-12287500893) (2186735754659) := rfl
  have hBridge7 : q11EdgeS000G016082P06LogH0 = N3.frac (962561219974416764237232006951842824695024203810445328510369906531726951058484348635004191021829462564438139714780385404027372) (962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385) := rfl
  have hBridge8 : q11EdgeS000G016082P06LogP6 = N3.frac (11845755074658133885426553708373517599914521293934809944760284533432957135604079491818387157745412300558221670964014002801) (11955167693891650266373690948317232927554238073441120936151163888315159284556013252344666915270035144442364550433256464442679951292060243423019053681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1087224126883 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1087224126882 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G016082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186735754659 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186735754658 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12287500893 : Int) * 1 < (0 : Int) * 2186735754659 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12287500892 rfl
  have hBridge16 : q11EdgeS000G016082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G016082P06LogY) = N3.frac (12287500893) (2186735754659) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12287500893) (2186735754659))
  have hInt18 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2104844882305423984536266291502148819307440466513371095219164987985057931911379871746084518860569118714466907044485104745818363392410554715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12287500893 : Int) * (962561219974416764237232006951842824695024203810445328510369906531726951058484348635004191021829462564438139714780385404027372 : Int) * (2104844882305423984536266291502148819307440466513371095219164987985057931911379871746084518860569118714466907044485104745818363392410554715 : Int) = (-11827471850002815427719158749268950916435752356977460976798848586268921443963293729079137328239472103754243711788622750950870499246443196 : Int) * 2186735754659 * 962551089138638932591351060391747941625908300295664130492980600887995411596581456683831831153168194818169633613312802766129385 := rfl
  have hBridge22 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogH0) = N3.frac (-11827471850002815427719158749268950916435752356977460976798848586268921443963293729079137328239472103754243711788622750950870499246443196) (2104844882305423984536266291502148819307440466513371095219164987985057931911379871746084518860569118714466907044485104745818363392410554715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2104844882305423984536266291502148819307440466513371095219164987985057931911379871746084518860569118714466907044485104745818363392410554715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2104844882305423984536266291502148819307440466513371095219164987985057931911379871746084518860569118714466907044485104745818363392410554715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-11827471850002815427719158749268950916435752356977460976798848586268921443963293729079137328239472103754243711788622750950870499246443196 : Int) * (2104844882305423984536266291502148819307440466513371095219164987985057931911379871746084518860569118714466907044485104745818363392410554715 : Int) = (-23654943700005630855438317498537901832871504713954921953597697172537842887926587458158274656478944207508487423577245501901740998492886392 : Int) * 1 * 2104844882305423984536266291502148819307440466513371095219164987985057931911379871746084518860569118714466907044485104745818363392410554715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogH0)) = N3.frac (-23654943700005630855438317498537901832871504713954921953597697172537842887926587458158274656478944207508487423577245501901740998492886392) (2104844882305423984536266291502148819307440466513371095219164987985057931911379871746084518860569118714466907044485104745818363392410554715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11955167693891650266373690948317232927554238073441120936151163888315159284556013252344666915270035144442364550433256464442679951292060243423019053681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26142792649177054549817571447171721711970000668680019855317399920216038630143384163122320208137009912351626114922056340183953943137052718516526811723257566849779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12287500893 : Int) * (11845755074658133885426553708373517599914521293934809944760284533432957135604079491818387157745412300558221670964014002801 : Int) * (26142792649177054549817571447171721711970000668680019855317399920216038630143384163122320208137009912351626114922056340183953943137052718516526811723257566849779 : Int) = (145554726058121101786892338377552059086500897122891492680027276875491549159365848850161418394616485509762333180462274230281792001293 : Int) * 2186735754659 * 11955167693891650266373690948317232927554238073441120936151163888315159284556013252344666915270035144442364550433256464442679951292060243423019053681 := rfl
  have hBridge32 : ((-q11EdgeS000G016082P06LogY) * q11EdgeS000G016082P06LogP6) = N3.frac (145554726058121101786892338377552059086500897122891492680027276875491549159365848850161418394616485509762333180462274230281792001293) (26142792649177054549817571447171721711970000668680019855317399920216038630143384163122320208137009912351626114922056340183953943137052718516526811723257566849779) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186735754659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12287500893 : Int) * (-12287500893 : Int) * (4781813260704066240206281 : Int) = (150982678195475797449 : Int) * 2186735754659 * 2186735754659 := rfl
  have hBridge37 : (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) = N3.frac (150982678195475797449) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G016082P06LogY ^ 2) = (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogY) := pow_two q11EdgeS000G016082P06LogY
  have hBridge39 : (q11EdgeS000G016082P06LogY ^ 2) = N3.frac (150982678195475797449) (4781813260704066240206281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4781813260704066240206281 - (150982678195475797449 : Int) * 1) * (4781813260704066240206281 : Int) = (4781662278025870764408832 : Int) * 1 * 4781813260704066240206281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G016082P06LogY ^ 2)) = N3.frac (4781662278025870764408832) (4781813260704066240206281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26142792649177054549817571447171721711970000668680019855317399920216038630143384163122320208137009912351626114922056340183953943137052718516526811723257566849779 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4781813260704066240206281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26141967207313375292781244653987910281400426705304666728502192708989365760901827276123233558521686682612625508791431283055036864052963486180270770817108686143488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4781662278025870764408832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (145554726058121101786892338377552059086500897122891492680027276875491549159365848850161418394616485509762333180462274230281792001293 : Int) * 4781813260704066240206281 * (26141967207313375292781244653987910281400426705304666728502192708989365760901827276123233558521686682612625508791431283055036864052963486180270770817108686143488 : Int) = (145554726058121101786892338377552059086500897122891492680027276875491549159365848850161418394616485509762333180462274230281792001293 : Int) * 26142792649177054549817571447171721711970000668680019855317399920216038630143384163122320208137009912351626114922056340183953943137052718516526811723257566849779 * (4781662278025870764408832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G016082P06LogY) * q11EdgeS000G016082P06LogP6) / ((1 : Rat) - (q11EdgeS000G016082P06LogY ^ 2))) = N3.frac (145554726058121101786892338377552059086500897122891492680027276875491549159365848850161418394616485509762333180462274230281792001293) (26141967207313375292781244653987910281400426705304666728502192708989365760901827276123233558521686682612625508791431283055036864052963486180270770817108686143488) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26141967207313375292781244653987910281400426705304666728502192708989365760901827276123233558521686682612625508791431283055036864052963486180270770817108686143488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13070983603656687646390622326993955140700213352652333364251096354494682880450913638061616779260843341306312754395715641527518432026481743090135385408554343071744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (145554726058121101786892338377552059086500897122891492680027276875491549159365848850161418394616485509762333180462274230281792001293 : Int) * (13070983603656687646390622326993955140700213352652333364251096354494682880450913638061616779260843341306312754395715641527518432026481743090135385408554343071744 : Int) = (145554726058121101786892338377552059086500897122891492680027276875491549159365848850161418394616485509762333180462274230281792001293 : Int) * 1 * 26141967207313375292781244653987910281400426705304666728502192708989365760901827276123233558521686682612625508791431283055036864052963486180270770817108686143488 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G016082P06LogY) * q11EdgeS000G016082P06LogP6) / ((1 : Rat) - (q11EdgeS000G016082P06LogY ^ 2)))) = N3.frac (145554726058121101786892338377552059086500897122891492680027276875491549159365848850161418394616485509762333180462274230281792001293) (13070983603656687646390622326993955140700213352652333364251096354494682880450913638061616779260843341306312754395715641527518432026481743090135385408554343071744) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G016082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G016082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G016082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G016082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((271806031721 : Int) * 1099511627776 - (1087224126883 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G016082P06LogUp - q11EdgeS000G016082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1087224126883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1087224126883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1087224126883 : Int) = (1 : Int) * 1099511627776 * (1087224126883 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G016082P06LogUp - q11EdgeS000G016082P06LogDown) / q11EdgeS000G016082P06LogDown) = N3.frac (1) (1087224126883) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2104844882305423984536266291502148819307440466513371095219164987985057931911379871746084518860569118714466907044485104745818363392410554715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13070983603656687646390622326993955140700213352652333364251096354494682880450913638061616779260843341306312754395715641527518432026481743090135385408554343071744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-23654943700005630855438317498537901832871504713954921953597697172537842887926587458158274656478944207508487423577245501901740998492886392 : Int) * 13070983603656687646390622326993955140700213352652333364251096354494682880450913638061616779260843341306312754395715641527518432026481743090135385408554343071744 - (145554726058121101786892338377552059086500897122891492680027276875491549159365848850161418394616485509762333180462274230281792001293 : Int) * 2104844882305423984536266291502148819307440466513371095219164987985057931911379871746084518860569118714466907044485104745818363392410554715) * (5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440 : Int) = (-56554975989571322462304652233958004657357142755330082335791699380956357637971520895214973524794721936500176936850116811909935461021090093258249264369533529204877 : Int) * 2104844882305423984536266291502148819307440466513371095219164987985057931911379871746084518860569118714466907044485104745818363392410554715 * 13070983603656687646390622326993955140700213352652333364251096354494682880450913638061616779260843341306312754395715641527518432026481743090135385408554343071744 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P06LogY) * q11EdgeS000G016082P06LogP6) / ((1 : Rat) - (q11EdgeS000G016082P06LogY ^ 2))))) = N3.frac (-56554975989571322462304652233958004657357142755330082335791699380956357637971520895214973524794721936500176936850116811909935461021090093258249264369533529204877) (5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G016082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (479920262089521860490836104954974434773405279233088335536639413497967997453079390588161703111212223663609543842539837073144397385615870579691135729054777344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-56554975989571322462304652233958004657357142755330082335791699380956357637971520895214973524794721936500176936850116811909935461021090093258249264369533529204877 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440) * (479920262089521860490836104954974434773405279233088335536639413497967997453079390588161703111212223663609543842539837073144397385615870579691135729054777344000000000000000000000 : Int) = (327261873754319453490959797642536383013890522342351334744012060932074870729350519926166255406598201832032658330732036732323322146786436107036335025548414951283846087520260120323 : Int) * 5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P06LogY) * q11EdgeS000G016082P06LogP6) / ((1 : Rat) - (q11EdgeS000G016082P06LogY ^ 2))))) + ((q11EdgeS000G016082P06LogK : Rat) * L2.lo)) = N3.frac (327261873754319453490959797642536383013890522342351334744012060932074870729350519926166255406598201832032658330732036732323322146786436107036335025548414951283846087520260120323) (479920262089521860490836104954974434773405279233088335536639413497967997453079390588161703111212223663609543842539837073144397385615870579691135729054777344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2104844882305423984536266291502148819307440466513371095219164987985057931911379871746084518860569118714466907044485104745818363392410554715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13070983603656687646390622326993955140700213352652333364251096354494682880450913638061616779260843341306312754395715641527518432026481743090135385408554343071744 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-23654943700005630855438317498537901832871504713954921953597697172537842887926587458158274656478944207508487423577245501901740998492886392 : Int) * 13070983603656687646390622326993955140700213352652333364251096354494682880450913638061616779260843341306312754395715641527518432026481743090135385408554343071744 + (145554726058121101786892338377552059086500897122891492680027276875491549159365848850161418394616485509762333180462274230281792001293 : Int) * 2104844882305423984536266291502148819307440466513371095219164987985057931911379871746084518860569118714466907044485104745818363392410554715) * (5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440 : Int) = (-56554975989571322462304652121880865592603894379422981785076613884350666853345071531593970330666229083788473322225824648055241618504093544302298107052553688209267 : Int) * 2104844882305423984536266291502148819307440466513371095219164987985057931911379871746084518860569118714466907044485104745818363392410554715 * 13070983603656687646390622326993955140700213352652333364251096354494682880450913638061616779260843341306312754395715641527518432026481743090135385408554343071744 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P06LogY) * q11EdgeS000G016082P06LogP6) / ((1 : Rat) - (q11EdgeS000G016082P06LogY ^ 2))))) = N3.frac (-56554975989571322462304652121880865592603894379422981785076613884350666853345071531593970330666229083788473322225824648055241618504093544302298107052553688209267) (5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1087224126883 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-56554975989571322462304652121880865592603894379422981785076613884350666853345071531593970330666229083788473322225824648055241618504093544302298107052553688209267 : Int) * 1087224126883 + (1 : Int) * 5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440) * (5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440 : Int) = (-56554975984942719616785412392218261587254041250385941056427954940003522878523154473430887415142590082414757073226822061006109820978372321376654870134208164681587 : Int) * 5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440 * 1087224126883 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P06LogY) * q11EdgeS000G016082P06LogP6) / ((1 : Rat) - (q11EdgeS000G016082P06LogY ^ 2))))) + ((q11EdgeS000G016082P06LogUp - q11EdgeS000G016082P06LogDown) / q11EdgeS000G016082P06LogDown)) = N3.frac (-56554975984942719616785412392218261587254041250385941056427954940003522878523154473430887415142590082414757073226822061006109820978372321376654870134208164681587) (5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G016082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (479920262089521860490836104954974434773405279233088335536639413497967997453079390588161703111212223663609543842539837073144397385615870579691135729054777344000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-56554975984942719616785412392218261587254041250385941056427954940003522878523154473430887415142590082414757073226822061006109820978372321376654870134208164681587 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440) * (479920262089521860490836104954974434773405279233088335536639413497967997453079390588161703111212223663609543842539837073144397385615870579691135729054777344000000000000000000000 : Int) = (327261873754760871456901376367316233765191667047249865132704280340274560890548662790228043871967019505214110349816845028270087669789543968924237189107901420134267241865037553917 : Int) * 5032328687407824743860389595892672729169582140771148345236672096480452908973601750653722460015424686402930410442350521988094596330195471089702123382293422082621440 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P06LogY) * q11EdgeS000G016082P06LogP6) / ((1 : Rat) - (q11EdgeS000G016082P06LogY ^ 2))))) + ((q11EdgeS000G016082P06LogUp - q11EdgeS000G016082P06LogDown) / q11EdgeS000G016082P06LogDown)) + ((q11EdgeS000G016082P06LogK : Rat) * L2.hi)) = N3.frac (327261873754760871456901376367316233765191667047249865132704280340274560890548662790228043871967019505214110349816845028270087669789543968924237189107901420134267241865037553917) (479920262089521860490836104954974434773405279233088335536639413497967997453079390588161703111212223663609543842539837073144397385615870579691135729054777344000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (479920262089521860490836104954974434773405279233088335536639413497967997453079390588161703111212223663609543842539837073144397385615870579691135729054777344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749766709065 : Int) * 479920262089521860490836104954974434773405279233088335536639413497967997453079390588161703111212223663609543842539837073144397385615870579691135729054777344000000000000000000000 ≤ (327261873754319453490959797642536383013890522342351334744012060932074870729350519926166255406598201832032658330732036732323322146786436107036335025548414951283846087520260120323 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 162508859357700804146623903641589845207584015930341596458931369649330071829247927552188988067568214068700479735883408585384118715364631392380357855595929343250164275279348891648 rfl
  have hInt115 : (327261873754319453490959797642536383013890522342351334744012060932074870729350519926166255406598201832032658330732036732323322146786436107036335025548414951283846087520260120323 : Int) * 1099511627776 < ((749766709065 : Int)+1) * 479920262089521860490836104954974434773405279233088335536639413497967997453079390588161703111212223663609543842539837073144397385615870579691135729054777344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317411402731821056344212201313384589565821263302746739077708043848637925623831463035972715043644009594909064106656428487760278670251239187310777873458848000749835724720651108351 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P06LogY) * q11EdgeS000G016082P06LogP6) / ((1 : Rat) - (q11EdgeS000G016082P06LogY ^ 2))))) + ((q11EdgeS000G016082P06LogK : Rat) * L2.lo))) = N3.frac (749766709065) 1099511627776 := root129_rdn_cert (749766709065 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (479920262089521860490836104954974434773405279233088335536639413497967997453079390588161703111212223663609543842539837073144397385615870579691135729054777344000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749766709067 : Int)-1) * 479920262089521860490836104954974434773405279233088335536639413497967997453079390588161703111212223663609543842539837073144397385615870579691135729054777344000000000000000000000 < (327261873754760871456901376367316233765191667047249865132704280340274560890548662790228043871967019505214110349816845028270087669789543968924237189107901420134267241865037553917 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167932783530175095857731805496073574889285045278437406298072686949183969308944263563477008988651080520270323162680474751582818461019061109812379698914034876021335010650034798591 rfl
  have hInt119 : (327261873754760871456901376367316233765191667047249865132704280340274560890548662790228043871967019505214110349816845028270087669789543968924237189107901420134267241865037553917 : Int) * 1099511627776 ≤ (749766709067 : Int) * 479920262089521860490836104954974434773405279233088335536639413497967997453079390588161703111212223663609543842539837073144397385615870579691135729054777344000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311987478559346764633104299458900859884120233954650929238566726548784028144135127024684694122561143143339220679859362321561578924596809469878756030140742467978664989349965201408 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P06LogY) * q11EdgeS000G016082P06LogP6) / ((1 : Rat) - (q11EdgeS000G016082P06LogY ^ 2))))) + ((q11EdgeS000G016082P06LogUp - q11EdgeS000G016082P06LogDown) / q11EdgeS000G016082P06LogDown)) + ((q11EdgeS000G016082P06LogK : Rat) * L2.hi))) = N3.frac (749766709067) 1099511627776 := root129_rup_cert (749766709067 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G016082P06LogPositive.lo = N3.frac (749766709065) (1099511627776) := rfl
  have hBridge122 : q11EdgeS000G016082P06LogPositive.hi = N3.frac (749766709067) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749766709065 : Int) * 1099511627776 = (749766709065 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G016082P06LogY) * q11EdgeS000G016082P06LogP6) / ((1 : Rat) - (q11EdgeS000G016082P06LogY ^ 2))))) + ((q11EdgeS000G016082P06LogK : Rat) * L2.lo))) = q11EdgeS000G016082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749766709067 : Int) * 1099511627776 = (749766709067 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G016082P06LogY * q11EdgeS000G016082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G016082P06LogY) * q11EdgeS000G016082P06LogP6) / ((1 : Rat) - (q11EdgeS000G016082P06LogY ^ 2))))) + ((q11EdgeS000G016082P06LogUp - q11EdgeS000G016082P06LogDown) / q11EdgeS000G016082P06LogDown)) + ((q11EdgeS000G016082P06LogK : Rat) * L2.hi))) = q11EdgeS000G016082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G016082P06LogValue : QI := ⟨((749766709065 : Rat) / 1099511627776), ((749766709067 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G016082P06LogValue_exact : logI q11EdgeS000G016082P06LogArgument = q11EdgeS000G016082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G016082P06LogArgument q11EdgeS000G016082P06LogK q11EdgeS000G016082P06LogPositive q11EdgeS000G016082P06LogValue q11EdgeS000G016082P06LogK_exact q11EdgeS000G016082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P06LogArgument = N3.frac (49457068895145105985401280217623232401349521) (25008009379714108465839870883494888025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25008009379714108465839870883494888025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25008009379714108465839870883494888024999999 rfl
  have hInt7 : (0 : Int) * 25008009379714108465839870883494888025000000 < (49457068895145105985401280217623232401349521 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49457068895145105985401280217623232401349520 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G016082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P06LogPositive.lo = N3.frac (749766709065) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G016082P06LogPositive.hi = N3.frac (749766709067) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G016082P06LogValue.lo = N3.frac (749766709065) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G016082P06LogValue.hi = N3.frac (749766709067) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (749766709065 : Int) * 1099511627776 = (749766709065 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G016082P06LogPositive.lo = q11EdgeS000G016082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (749766709067 : Int) * 1099511627776 = (749766709067 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G016082P06LogPositive.hi = q11EdgeS000G016082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G016082P06AtanMagnitude : Rat := ((7031078834918984033961 : Rat) / 144911394650000000000)
def q11EdgeS000G016082P06AtanReduced : Rat := ((144911394650000000000 : Rat) / 7031078834918984033961)
def q11EdgeS000G016082P06AtanRatio : Rat := ((144911394650000000000 : Rat) / 7031078834918984033961)
def q11EdgeS000G016082P06AtanDown : Rat := ((2832633639 : Rat) / 137438953472)
def q11EdgeS000G016082P06AtanUp : Rat := ((22661069113 : Rat) / 1099511627776)
def q11EdgeS000G016082P06AtanIndex : Nat := 0
theorem q11EdgeS000G016082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G016082P06AtanArgument = q11EdgeS000G016082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G016082P06AtanArgument = N3.frac (7031078834918984033961) (144911394650000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (0 : Int) * 144911394650000000000 ≤ (7031078834918984033961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031078834918984033961 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G016082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G016082P06AtanMagnitude = N3.frac (7031078834918984033961) (144911394650000000000) := rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7031078834918984033961 : Int) * 144911394650000000000 = (7031078834918984033961 : Int) * 144911394650000000000 := rfl
  have hBridge11 : q11EdgeS000G016082P06AtanArgument = q11EdgeS000G016082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G016082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G016082P06AtanMagnitude = q11EdgeS000G016082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G016082P06AtanMagnitude = N3.frac (7031078834918984033961) (144911394650000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt5 : (1 : Int) * 144911394650000000000 < (7031078834918984033961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6886167440268984033960 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G016082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (144911394650000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (7031078834918984033961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (7031078834918984033961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 144911394650000000000 * (7031078834918984033961 : Int) = (144911394650000000000 : Int) * 1 * (7031078834918984033961 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G016082P06AtanMagnitude) = N3.frac (144911394650000000000) (7031078834918984033961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G016082P06AtanReduced = N3.frac (144911394650000000000) (7031078834918984033961) := rfl
  have hInt14 : (7031078834918984033961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7031078834918984033961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (144911394650000000000 : Int) * 7031078834918984033961 = (144911394650000000000 : Int) * 7031078834918984033961 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G016082P06AtanMagnitude) = q11EdgeS000G016082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G016082P06AtanIndex_exact : atIdx q11EdgeS000G016082P06AtanReduced = q11EdgeS000G016082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G016082P06AtanReduced = N3.frac (144911394650000000000) (7031078834918984033961) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (7031078834918984033961 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7031078834918984033960 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (144911394650000000000 : Int) * 8 < (1 : Int) * 7031078834918984033961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5871787677718984033960 rfl
  have hBridge13 : q11EdgeS000G016082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G016082P06AtanIndex]
theorem q11EdgeS000G016082P06AtanRatio_exact : (q11EdgeS000G016082P06AtanReduced - (q11EdgeS000G016082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G016082P06AtanReduced * ((q11EdgeS000G016082P06AtanIndex : Rat) / 4)) = q11EdgeS000G016082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G016082P06AtanReduced = N3.frac (144911394650000000000) (7031078834918984033961) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G016082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G016082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G016082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G016082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (7031078834918984033961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7031078834918984033961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((144911394650000000000 : Int) * 1 - (0 : Int) * 7031078834918984033961) * (7031078834918984033961 : Int) = (144911394650000000000 : Int) * 7031078834918984033961 * 1 := rfl
  have hBridge16 : (q11EdgeS000G016082P06AtanReduced - ((q11EdgeS000G016082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (144911394650000000000) (7031078834918984033961) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (7031078834918984033961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (144911394650000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 7031078834918984033961 * 1 := rfl
  have hBridge22 : (q11EdgeS000G016082P06AtanReduced * ((q11EdgeS000G016082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G016082P06AtanReduced * ((q11EdgeS000G016082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (7031078834918984033961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7031078834918984033961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (144911394650000000000 : Int) * 1 * (7031078834918984033961 : Int) = (144911394650000000000 : Int) * 7031078834918984033961 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P06AtanReduced - ((q11EdgeS000G016082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P06AtanReduced * ((q11EdgeS000G016082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (144911394650000000000) (7031078834918984033961) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G016082P06AtanRatio = N3.frac (144911394650000000000) (7031078834918984033961) := rfl
  have hInt35 : (7031078834918984033961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7031078834918984033961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (144911394650000000000 : Int) * 7031078834918984033961 = (144911394650000000000 : Int) * 7031078834918984033961 := rfl
  have hBridge38 : ((q11EdgeS000G016082P06AtanReduced - ((q11EdgeS000G016082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G016082P06AtanReduced * ((q11EdgeS000G016082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G016082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G016082P06AtanDown_exact : rdn q11EdgeS000G016082P06AtanRatio = q11EdgeS000G016082P06AtanDown := by
  have hBridge1 : q11EdgeS000G016082P06AtanRatio = N3.frac (144911394650000000000) (7031078834918984033961) := rfl
  have hInt2 : 0 < (7031078834918984033961 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (22661069112 : Int) * 7031078834918984033961 ≤ (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4892301683985223887368 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 < ((22661069112 : Int)+1) * 7031078834918984033961 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2138777150933760146592 rfl
  have hBridge5 : (rdn q11EdgeS000G016082P06AtanRatio) = N3.frac (22661069112) 1099511627776 := root129_rdn_cert (22661069112 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22661069112 : Int) * 137438953472 = (2832633639 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G016082P06AtanRatio) = q11EdgeS000G016082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G016082P06AtanUp_exact : rup q11EdgeS000G016082P06AtanRatio = q11EdgeS000G016082P06AtanUp := by
  have hBridge1 : q11EdgeS000G016082P06AtanRatio = N3.frac (144911394650000000000) (7031078834918984033961) := rfl
  have hInt2 : 0 < (7031078834918984033961 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((22661069113 : Int)-1) * 7031078834918984033961 < (144911394650000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4892301683985223887367 rfl
  have hInt4 : (144911394650000000000 : Int) * 1099511627776 ≤ (22661069113 : Int) * 7031078834918984033961 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2138777150933760146593 rfl
  have hBridge5 : (rup q11EdgeS000G016082P06AtanRatio) = N3.frac (22661069113) 1099511627776 := root129_rup_cert (22661069113 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G016082P06AtanUp = N3.frac (22661069113) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (22661069113 : Int) * 1099511627776 = (22661069113 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G016082P06AtanRatio) = q11EdgeS000G016082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G016082P06AtanH0 : Rat := ((84159851122482315406066299252068921572693506530736197858888077429223315525869625348385547526781988759459749379463 : Rat) / (35 * 2 ^ 370))
def q11EdgeS000G016082P06AtanH1 : Rat := ((4454880854407140622791547655591189447057469097394837407929704499217153553902184789399523611 : Rat) / (105 * 2 ^ 296))
def q11EdgeS000G016082P06AtanH2 : Rat := ((47165596433946234978606603686574461678109289011751330922009427506023 : Rat) / (35 * 2 ^ 222))
def q11EdgeS000G016082P06AtanH3 : Rat := ((356694079831016305740675613368727934570399701 : Rat) / (7 * 2 ^ 148))
def q11EdgeS000G016082P06AtanH4 : Rat := ((18882900993297203632885 : Rat) / (9 * 2 ^ 74))
def q11EdgeS000G016082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G016082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G016082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G016082P06AtanP1 : Rat := ((8023813332794382321 : Rat) / (1 * 2 ^ 74))
def q11EdgeS000G016082P06AtanP2 : Rat := ((64381580399528893140520850415917347041 : Rat) / (1 * 2 ^ 148))
def q11EdgeS000G016082P06AtanP3 : Rat := ((516585783196113408567540418430743286499936788098592062161 : Rat) / (1 * 2 ^ 222))
def q11EdgeS000G016082P06AtanP4 : Rat := ((4144987894741002951699125199530560543742013447187729670879849269623631455681 : Rat) / (1 * 2 ^ 296))
def q11EdgeS000G016082P06AtanP5 : Rat := ((33258609134094177275236054447369073801983011461236985907407906358430657471281550091304481415601 : Rat) / (1 * 2 ^ 370))
def q11EdgeS000G016082P06AtanP6 : Rat := ((266860871400341886481784019898365339451626632590621687782502714997154463762355112347827343859853752457158487989921 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS000G016082P06AtanH6_exact : hsum (-q11EdgeS000G016082P06AtanDown ^ 2) 6 0 = q11EdgeS000G016082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2832633639 : Int) * (2832633639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8023813332794382321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06AtanDown ^ 2) = (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) := pow_two q11EdgeS000G016082P06AtanDown
  have hBridge8 : (q11EdgeS000G016082P06AtanDown ^ 2) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P06AtanDown ^ 2)) = N3.frac (-8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G016082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G016082P06AtanH5_exact : hsum (-q11EdgeS000G016082P06AtanDown ^ 2) 5 1 = q11EdgeS000G016082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2832633639 : Int) * (2832633639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8023813332794382321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06AtanDown ^ 2) = (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) := pow_two q11EdgeS000G016082P06AtanDown
  have hBridge8 : (q11EdgeS000G016082P06AtanDown ^ 2) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P06AtanDown ^ 2)) = N3.frac (-8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8023813332794382321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH6)) = q11EdgeS000G016082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P06AtanDown ^ 2) 5 0 q11EdgeS000G016082P06AtanH6 q11EdgeS000G016082P06AtanH5 q11EdgeS000G016082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4c02b915c609e761 : q11EdgeS000G016082P06AtanH4 = N3.frac (18882900993297203632885) (((9 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P06AtanH4_exact : hsum (-q11EdgeS000G016082P06AtanDown ^ 2) 4 2 = q11EdgeS000G016082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2832633639 : Int) * (2832633639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8023813332794382321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06AtanDown ^ 2) = (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) := pow_two q11EdgeS000G016082P06AtanDown
  have hBridge8 : (q11EdgeS000G016082P06AtanDown ^ 2) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P06AtanDown ^ 2)) = N3.frac (-8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P06AtanH4 = N3.frac (18882900993297203632885) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4c02b915c609e761
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8023813332794382321 : Int) * (1 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (-729437575708580211 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH5) = N3.frac (-729437575708580211) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 74 : Nat) : Int) + (-729437575708580211 : Int) * 9) * (((9 * 2 ^ 74 : Nat) : Int) : Int) = (18882900993297203632885 : Int) * 9 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH5)) = N3.frac (18882900993297203632885) (((9 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (18882900993297203632885 : Int) * ((9 * 2 ^ 74 : Nat) : Int) = (18882900993297203632885 : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH5)) = q11EdgeS000G016082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P06AtanDown ^ 2) 4 1 q11EdgeS000G016082P06AtanH5 q11EdgeS000G016082P06AtanH4 q11EdgeS000G016082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_952d1aa638e6ce6c : q11EdgeS000G016082P06AtanH3 = N3.frac (356694079831016305740675613368727934570399701) (((7 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P06AtanH3_exact : hsum (-q11EdgeS000G016082P06AtanDown ^ 2) 3 3 = q11EdgeS000G016082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2832633639 : Int) * (2832633639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8023813332794382321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06AtanDown ^ 2) = (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) := pow_two q11EdgeS000G016082P06AtanDown
  have hBridge8 : (q11EdgeS000G016082P06AtanDown ^ 2) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P06AtanDown ^ 2)) = N3.frac (-8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P06AtanH3 = N3.frac (356694079831016305740675613368727934570399701) (((7 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_952d1aa638e6ce6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P06AtanH4 = N3.frac (18882900993297203632885) (((9 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4c02b915c609e761
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-8023813332794382321 : Int) * (18882900993297203632885 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (-16834763639094931985125570520835646469565 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((9 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH4) = N3.frac (-16834763639094931985125570520835646469565) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 148 : Nat) : Int) + (-16834763639094931985125570520835646469565 : Int) * 7) * (((7 * 2 ^ 148 : Nat) : Int) : Int) = (356694079831016305740675613368727934570399701 : Int) * 7 * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH4)) = N3.frac (356694079831016305740675613368727934570399701) (((7 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (356694079831016305740675613368727934570399701 : Int) * ((7 * 2 ^ 148 : Nat) : Int) = (356694079831016305740675613368727934570399701 : Int) * ((7 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH4)) = q11EdgeS000G016082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P06AtanDown ^ 2) 3 2 q11EdgeS000G016082P06AtanH4 q11EdgeS000G016082P06AtanH3 q11EdgeS000G016082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_579d3035bed2c2db : q11EdgeS000G016082P06AtanH2 = N3.frac (47165596433946234978606603686574461678109289011751330922009427506023) (((35 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P06AtanH2_exact : hsum (-q11EdgeS000G016082P06AtanDown ^ 2) 2 4 = q11EdgeS000G016082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2832633639 : Int) * (2832633639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8023813332794382321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06AtanDown ^ 2) = (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) := pow_two q11EdgeS000G016082P06AtanDown
  have hBridge8 : (q11EdgeS000G016082P06AtanDown ^ 2) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P06AtanDown ^ 2)) = N3.frac (-8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P06AtanH2 = N3.frac (47165596433946234978606603686574461678109289011751330922009427506023) (((35 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_579d3035bed2c2db
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P06AtanH3 = N3.frac (356694079831016305740675613368727934570399701) (((7 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_952d1aa638e6ce6c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-8023813332794382321 : Int) * (356694079831016305740675613368727934570399701 : Int) * (((7 * 2 ^ 222 : Nat) : Int) : Int) = (-2862046713476932412134543141978400151142745538934183984378086021 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((7 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH3) = N3.frac (-2862046713476932412134543141978400151142745538934183984378086021) (((7 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 222 : Nat) : Int) + (-2862046713476932412134543141978400151142745538934183984378086021 : Int) * 5) * (((35 * 2 ^ 222 : Nat) : Int) : Int) = (47165596433946234978606603686574461678109289011751330922009427506023 : Int) * 5 * ((7 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH3)) = N3.frac (47165596433946234978606603686574461678109289011751330922009427506023) (((35 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (47165596433946234978606603686574461678109289011751330922009427506023 : Int) * ((35 * 2 ^ 222 : Nat) : Int) = (47165596433946234978606603686574461678109289011751330922009427506023 : Int) * ((35 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH3)) = q11EdgeS000G016082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P06AtanDown ^ 2) 2 3 q11EdgeS000G016082P06AtanH3 q11EdgeS000G016082P06AtanH2 q11EdgeS000G016082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_65271865a43f8b7c : q11EdgeS000G016082P06AtanH1 = N3.frac (4454880854407140622791547655591189447057469097394837407929704499217153553902184789399523611) (((105 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P06AtanH1_exact : hsum (-q11EdgeS000G016082P06AtanDown ^ 2) 1 5 = q11EdgeS000G016082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2832633639 : Int) * (2832633639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8023813332794382321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06AtanDown ^ 2) = (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) := pow_two q11EdgeS000G016082P06AtanDown
  have hBridge8 : (q11EdgeS000G016082P06AtanDown ^ 2) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P06AtanDown ^ 2)) = N3.frac (-8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P06AtanH1 = N3.frac (4454880854407140622791547655591189447057469097394837407929704499217153553902184789399523611) (((105 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_65271865a43f8b7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P06AtanH2 = N3.frac (47165596433946234978606603686574461678109289011751330922009427506023) (((35 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_579d3035bed2c2db
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-8023813332794382321 : Int) * (47165596433946234978606603686574461678109289011751330922009427506023 : Int) * (((35 * 2 ^ 296 : Nat) : Int) : Int) = (-378447941515896973559095934775093414206004583132713445617577915185179776704751792219383 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((35 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH2) = N3.frac (-378447941515896973559095934775093414206004583132713445617577915185179776704751792219383) (((35 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 296 : Nat) : Int) + (-378447941515896973559095934775093414206004583132713445617577915185179776704751792219383 : Int) * 3) * (((105 * 2 ^ 296 : Nat) : Int) : Int) = (4454880854407140622791547655591189447057469097394837407929704499217153553902184789399523611 : Int) * 3 * ((35 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH2)) = N3.frac (4454880854407140622791547655591189447057469097394837407929704499217153553902184789399523611) (((105 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (4454880854407140622791547655591189447057469097394837407929704499217153553902184789399523611 : Int) * ((105 * 2 ^ 296 : Nat) : Int) = (4454880854407140622791547655591189447057469097394837407929704499217153553902184789399523611 : Int) * ((105 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH2)) = q11EdgeS000G016082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P06AtanDown ^ 2) 1 4 q11EdgeS000G016082P06AtanH2 q11EdgeS000G016082P06AtanH1 q11EdgeS000G016082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ee573010c820ea1b : q11EdgeS000G016082P06AtanH0 = N3.frac (84159851122482315406066299252068921572693506530736197858888077429223315525869625348385547526781988759459749379463) (((35 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P06AtanH0_exact : hsum (-q11EdgeS000G016082P06AtanDown ^ 2) 0 6 = q11EdgeS000G016082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (2832633639 : Int) * (2832633639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8023813332794382321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G016082P06AtanDown ^ 2) = (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) := pow_two q11EdgeS000G016082P06AtanDown
  have hBridge8 : (q11EdgeS000G016082P06AtanDown ^ 2) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G016082P06AtanDown ^ 2)) = N3.frac (-8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G016082P06AtanH0 = N3.frac (84159851122482315406066299252068921572693506530736197858888077429223315525869625348385547526781988759459749379463) (((35 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ee573010c820ea1b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G016082P06AtanH1 = N3.frac (4454880854407140622791547655591189447057469097394837407929704499217153553902184789399523611) (((105 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_65271865a43f8b7c
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-8023813332794382321 : Int) * (4454880854407140622791547655591189447057469097394837407929704499217153553902184789399523611 : Int) * (((35 * 2 ^ 370 : Nat) : Int) : Int) = (-11915044131867481492685336860917488450956022137986307261230990491055934237941265353424575328121557204800160377 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((105 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH1) = N3.frac (-11915044131867481492685336860917488450956022137986307261230990491055934237941265353424575328121557204800160377) (((35 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 370 : Nat) : Int) + (-11915044131867481492685336860917488450956022137986307261230990491055934237941265353424575328121557204800160377 : Int) * 1) * (((35 * 2 ^ 370 : Nat) : Int) : Int) = (84159851122482315406066299252068921572693506530736197858888077429223315525869625348385547526781988759459749379463 : Int) * 1 * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH1)) = N3.frac (84159851122482315406066299252068921572693506530736197858888077429223315525869625348385547526781988759459749379463) (((35 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (84159851122482315406066299252068921572693506530736197858888077429223315525869625348385547526781988759459749379463 : Int) * ((35 * 2 ^ 370 : Nat) : Int) = (84159851122482315406066299252068921572693506530736197858888077429223315525869625348385547526781988759459749379463 : Int) * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G016082P06AtanDown ^ 2)) * q11EdgeS000G016082P06AtanH1)) = q11EdgeS000G016082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G016082P06AtanDown ^ 2) 0 5 q11EdgeS000G016082P06AtanH1 q11EdgeS000G016082P06AtanH0 q11EdgeS000G016082P06AtanH1_exact hBridge33
theorem q11EdgeS000G016082P06AtanP0_exact : (q11EdgeS000G016082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G016082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G016082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G016082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2eaf8b00ab125664 : q11EdgeS000G016082P06AtanP1 = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P06AtanP1_exact : (q11EdgeS000G016082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G016082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G016082P06AtanP1 = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2eaf8b00ab125664
  have hBridge2 : q11EdgeS000G016082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2832633639 : Int) * (2832633639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8023813332794382321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P06AtanDown ^ 2) = (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) := pow_two q11EdgeS000G016082P06AtanDown
  have hBridge10 : (q11EdgeS000G016082P06AtanDown ^ 2) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8023813332794382321 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8023813332794382321 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P06AtanP0 * (q11EdgeS000G016082P06AtanDown ^ 2)) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8023813332794382321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (8023813332794382321 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P06AtanP0 * (q11EdgeS000G016082P06AtanDown ^ 2)) = q11EdgeS000G016082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P06AtanDown ^ 2) 0 q11EdgeS000G016082P06AtanP0 q11EdgeS000G016082P06AtanP1 q11EdgeS000G016082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_84b2174a28a6454c : q11EdgeS000G016082P06AtanP2 = N3.frac (64381580399528893140520850415917347041) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P06AtanP2_exact : (q11EdgeS000G016082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G016082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G016082P06AtanP2 = N3.frac (64381580399528893140520850415917347041) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_84b2174a28a6454c
  have hBridge2 : q11EdgeS000G016082P06AtanP1 = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_2eaf8b00ab125664
  have hBridge3 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2832633639 : Int) * (2832633639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8023813332794382321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P06AtanDown ^ 2) = (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) := pow_two q11EdgeS000G016082P06AtanDown
  have hBridge10 : (q11EdgeS000G016082P06AtanDown ^ 2) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8023813332794382321 : Int) * (8023813332794382321 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (64381580399528893140520850415917347041 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P06AtanP1 * (q11EdgeS000G016082P06AtanDown ^ 2)) = N3.frac (64381580399528893140520850415917347041) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (64381580399528893140520850415917347041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (64381580399528893140520850415917347041 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P06AtanP1 * (q11EdgeS000G016082P06AtanDown ^ 2)) = q11EdgeS000G016082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P06AtanDown ^ 2) 1 q11EdgeS000G016082P06AtanP1 q11EdgeS000G016082P06AtanP2 q11EdgeS000G016082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_71f6a088feb5b04e : q11EdgeS000G016082P06AtanP3 = N3.frac (516585783196113408567540418430743286499936788098592062161) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P06AtanP3_exact : (q11EdgeS000G016082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G016082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G016082P06AtanP3 = N3.frac (516585783196113408567540418430743286499936788098592062161) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_71f6a088feb5b04e
  have hBridge2 : q11EdgeS000G016082P06AtanP2 = N3.frac (64381580399528893140520850415917347041) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_84b2174a28a6454c
  have hBridge3 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2832633639 : Int) * (2832633639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8023813332794382321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P06AtanDown ^ 2) = (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) := pow_two q11EdgeS000G016082P06AtanDown
  have hBridge10 : (q11EdgeS000G016082P06AtanDown ^ 2) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (64381580399528893140520850415917347041 : Int) * (8023813332794382321 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (516585783196113408567540418430743286499936788098592062161 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P06AtanP2 * (q11EdgeS000G016082P06AtanDown ^ 2)) = N3.frac (516585783196113408567540418430743286499936788098592062161) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (516585783196113408567540418430743286499936788098592062161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (516585783196113408567540418430743286499936788098592062161 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P06AtanP2 * (q11EdgeS000G016082P06AtanDown ^ 2)) = q11EdgeS000G016082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P06AtanDown ^ 2) 2 q11EdgeS000G016082P06AtanP2 q11EdgeS000G016082P06AtanP3 q11EdgeS000G016082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3bdf5a60a6e29dcc : q11EdgeS000G016082P06AtanP4 = N3.frac (4144987894741002951699125199530560543742013447187729670879849269623631455681) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P06AtanP4_exact : (q11EdgeS000G016082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G016082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G016082P06AtanP4 = N3.frac (4144987894741002951699125199530560543742013447187729670879849269623631455681) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3bdf5a60a6e29dcc
  have hBridge2 : q11EdgeS000G016082P06AtanP3 = N3.frac (516585783196113408567540418430743286499936788098592062161) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_71f6a088feb5b04e
  have hBridge3 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2832633639 : Int) * (2832633639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8023813332794382321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P06AtanDown ^ 2) = (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) := pow_two q11EdgeS000G016082P06AtanDown
  have hBridge10 : (q11EdgeS000G016082P06AtanDown ^ 2) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (516585783196113408567540418430743286499936788098592062161 : Int) * (8023813332794382321 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (4144987894741002951699125199530560543742013447187729670879849269623631455681 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P06AtanP3 * (q11EdgeS000G016082P06AtanDown ^ 2)) = N3.frac (4144987894741002951699125199530560543742013447187729670879849269623631455681) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4144987894741002951699125199530560543742013447187729670879849269623631455681 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (4144987894741002951699125199530560543742013447187729670879849269623631455681 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P06AtanP3 * (q11EdgeS000G016082P06AtanDown ^ 2)) = q11EdgeS000G016082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P06AtanDown ^ 2) 3 q11EdgeS000G016082P06AtanP3 q11EdgeS000G016082P06AtanP4 q11EdgeS000G016082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b740a27809b11f65 : q11EdgeS000G016082P06AtanP5 = N3.frac (33258609134094177275236054447369073801983011461236985907407906358430657471281550091304481415601) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P06AtanP5_exact : (q11EdgeS000G016082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G016082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G016082P06AtanP5 = N3.frac (33258609134094177275236054447369073801983011461236985907407906358430657471281550091304481415601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b740a27809b11f65
  have hBridge2 : q11EdgeS000G016082P06AtanP4 = N3.frac (4144987894741002951699125199530560543742013447187729670879849269623631455681) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_3bdf5a60a6e29dcc
  have hBridge3 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2832633639 : Int) * (2832633639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8023813332794382321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P06AtanDown ^ 2) = (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) := pow_two q11EdgeS000G016082P06AtanDown
  have hBridge10 : (q11EdgeS000G016082P06AtanDown ^ 2) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4144987894741002951699125199530560543742013447187729670879849269623631455681 : Int) * (8023813332794382321 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (33258609134094177275236054447369073801983011461236985907407906358430657471281550091304481415601 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P06AtanP4 * (q11EdgeS000G016082P06AtanDown ^ 2)) = N3.frac (33258609134094177275236054447369073801983011461236985907407906358430657471281550091304481415601) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33258609134094177275236054447369073801983011461236985907407906358430657471281550091304481415601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (33258609134094177275236054447369073801983011461236985907407906358430657471281550091304481415601 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P06AtanP4 * (q11EdgeS000G016082P06AtanDown ^ 2)) = q11EdgeS000G016082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P06AtanDown ^ 2) 4 q11EdgeS000G016082P06AtanP4 q11EdgeS000G016082P06AtanP5 q11EdgeS000G016082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_2332d170bbc39129 : q11EdgeS000G016082P06AtanP6 = N3.frac (266860871400341886481784019898365339451626632590621687782502714997154463762355112347827343859853752457158487989921) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P06AtanP6_exact : (q11EdgeS000G016082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G016082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G016082P06AtanP6 = N3.frac (266860871400341886481784019898365339451626632590621687782502714997154463762355112347827343859853752457158487989921) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_2332d170bbc39129
  have hBridge2 : q11EdgeS000G016082P06AtanP5 = N3.frac (33258609134094177275236054447369073801983011461236985907407906358430657471281550091304481415601) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_b740a27809b11f65
  have hBridge3 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (2832633639 : Int) * (2832633639 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (8023813332794382321 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G016082P06AtanDown ^ 2) = (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanDown) := pow_two q11EdgeS000G016082P06AtanDown
  have hBridge10 : (q11EdgeS000G016082P06AtanDown ^ 2) = N3.frac (8023813332794382321) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33258609134094177275236054447369073801983011461236985907407906358430657471281550091304481415601 : Int) * (8023813332794382321 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (266860871400341886481784019898365339451626632590621687782502714997154463762355112347827343859853752457158487989921 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G016082P06AtanP5 * (q11EdgeS000G016082P06AtanDown ^ 2)) = N3.frac (266860871400341886481784019898365339451626632590621687782502714997154463762355112347827343859853752457158487989921) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (266860871400341886481784019898365339451626632590621687782502714997154463762355112347827343859853752457158487989921 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (266860871400341886481784019898365339451626632590621687782502714997154463762355112347827343859853752457158487989921 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G016082P06AtanP5 * (q11EdgeS000G016082P06AtanDown ^ 2)) = q11EdgeS000G016082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G016082P06AtanDown ^ 2) 5 q11EdgeS000G016082P06AtanP5 q11EdgeS000G016082P06AtanP6 q11EdgeS000G016082P06AtanP5_exact hBridge19
def q11EdgeS000G016082P06AtanSeries : QI := ⟨((58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379 : Rat) / (455 * 2 ^ 481)), ((58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869 : Rat) / (455 * 2 ^ 481))⟩
def q11EdgeS000G016082P06AtanShifted : QI := ⟨((58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379 : Rat) / (455 * 2 ^ 481)), ((58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869 : Rat) / (455 * 2 ^ 481))⟩
def q11EdgeS000G016082P06AtanPositive : QI := ⟨((83995124555780342220921348830739998068101401439552767309628129625399456494217120853668942604446209016722115373798918144824371145999324495262441611397142047495711 : Rat) / (8678436279296875 * 2 ^ 481)), ((83995124555829622092709877470693146269635683932534752193260585177794792504929183497887172269417308127776506849354106560802948257505518330590156164836106160695777 : Rat) / (8678436279296875 * 2 ^ 481))⟩
def q11EdgeS000G016082P06AtanValue : QI := ⟨((1704450964883 : Rat) / 1099511627776), ((1704450964885 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_6df84f3709e14a48 : q11EdgeS000G016082P06AtanSeries.lo = N3.frac (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11d7394519d86c97 : q11EdgeS000G016082P06AtanSeries.hi = N3.frac (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P06AtanSeries_exact : atser q11EdgeS000G016082P06AtanRatio = q11EdgeS000G016082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G016082P06AtanRatio q11EdgeS000G016082P06AtanDown q11EdgeS000G016082P06AtanUp q11EdgeS000G016082P06AtanH0 q11EdgeS000G016082P06AtanP6 q11EdgeS000G016082P06AtanSeries
    q11EdgeS000G016082P06AtanDown_exact q11EdgeS000G016082P06AtanUp_exact q11EdgeS000G016082P06AtanH0_exact q11EdgeS000G016082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P06AtanDown = N3.frac (2832633639) (137438953472) := rfl
  have hBridge5 : q11EdgeS000G016082P06AtanUp = N3.frac (22661069113) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G016082P06AtanH0 = N3.frac (84159851122482315406066299252068921572693506530736197858888077429223315525869625348385547526781988759459749379463) (((35 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_ee573010c820ea1b
  have hBridge7 : q11EdgeS000G016082P06AtanP6 = N3.frac (266860871400341886481784019898365339451626632590621687782502714997154463762355112347827343859853752457158487989921) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_2332d170bbc39129
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (2832633639 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2832633639 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G016082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (2832633639 : Int) * (84159851122482315406066299252068921572693506530736197858888077429223315525869625348385547526781988759459749379463 : Int) * (((35 * 2 ^ 407 : Nat) : Int) : Int) = (238394025342775315801831343925650967593264410435829541490046143262054605201689275490163996265795914779365565558776269555857 : Int) * 137438953472 * ((35 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanH0) = N3.frac (238394025342775315801831343925650967593264410435829541490046143262054605201689275490163996265795914779365565558776269555857) (((35 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (2832633639 : Int) * (266860871400341886481784019898365339451626632590621687782502714997154463762355112347827343859853752457158487989921 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (755919081261461463749020775496755021642331412744488708735672506109769523332253593100080002781441840830526039434627717552519 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanP6) = N3.frac (755919081261461463749020775496755021642331412744488708735672506109769523332253593100080002781441840830526039434627717552519) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (755919081261461463749020775496755021642331412744488708735672506109769523332253593100080002781441840830526039434627717552519 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (755919081261461463749020775496755021642331412744488708735672506109769523332253593100080002781441840830526039434627717552519 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanP6) / (13 : Rat)) = N3.frac (755919081261461463749020775496755021642331412744488708735672506109769523332253593100080002781441840830526039434627717552519) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((238394025342775315801831343925650967593264410435829541490046143262054605201689275490163996265795914779365565558776269555857 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (755919081261461463749020775496755021642331412744488708735672506109769523332253593100080002781441840830526039434627717552519 : Int) * ((35 * 2 ^ 407 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379 : Int) * ((35 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanH0) - ((q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanP6) / (13 : Rat))) = N3.frac (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((238394025342775315801831343925650967593264410435829541490046143262054605201689275490163996265795914779365565558776269555857 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (755919081261461463749020775496755021642331412744488708735672506109769523332253593100080002781441840830526039434627717552519 : Int) * ((35 * 2 ^ 407 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (58540765659745144636281697308292859722854246465961100382086956838714416806561728922871287043571978359391908729962669532869652940284221878332046709 : Int) * ((35 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanH0) + ((q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanP6) / (13 : Rat))) = N3.frac (58540765659745144636281697308292859722854246465961100382086956838714416806561728922871287043571978359391908729962669532869652940284221878332046709) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22661069113 : Int) * 137438953472 - (2832633639 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS000G016082P06AtanUp - q11EdgeS000G016082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((58540765659745144636281697308292859722854246465961100382086956838714416806561728922871287043571978359391908729962669532869652940284221878332046709 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 481 : Nat) : Int)) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869 : Int) * ((455 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanH0) + ((q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P06AtanUp - q11EdgeS000G016082P06AtanDown)) = N3.frac (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G016082P06AtanSeries.lo = N3.frac (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6df84f3709e14a48
  have hBridge52 : q11EdgeS000G016082P06AtanSeries.hi = N3.frac (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_11d7394519d86c97
  have hInt53 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanH0) - ((q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanP6) / (13 : Rat))) = q11EdgeS000G016082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanH0) + ((q11EdgeS000G016082P06AtanDown * q11EdgeS000G016082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G016082P06AtanUp - q11EdgeS000G016082P06AtanDown)) = q11EdgeS000G016082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_c217f9d26e2f0c8d : q11EdgeS000G016082P06AtanShifted.lo = N3.frac (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d750f57c8e28047d : q11EdgeS000G016082P06AtanShifted.hi = N3.frac (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869) (((455 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P06AtanShifted_exact : atanS q11EdgeS000G016082P06AtanReduced = q11EdgeS000G016082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G016082P06AtanReduced q11EdgeS000G016082P06AtanRatio q11EdgeS000G016082P06AtanIndex q11EdgeS000G016082P06AtanSeries q11EdgeS000G016082P06AtanShifted
    q11EdgeS000G016082P06AtanIndex_exact q11EdgeS000G016082P06AtanRatio_exact q11EdgeS000G016082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P06AtanSeries.lo = N3.frac (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6df84f3709e14a48
  have hBridge5 : q11EdgeS000G016082P06AtanSeries.hi = N3.frac (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_11d7394519d86c97
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 481 : Nat) : Int) + (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379 : Int) * 1) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379 : Int) * 1 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G016082P06AtanSeries.lo) = N3.frac (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 481 : Nat) : Int) + (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869 : Int) * 1) * (((455 * 2 ^ 481 : Nat) : Int) : Int) = (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869 : Int) * 1 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G016082P06AtanSeries.hi) = N3.frac (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869) (((455 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G016082P06AtanShifted.lo = N3.frac (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c217f9d26e2f0c8d
  have hBridge17 : q11EdgeS000G016082P06AtanShifted.hi = N3.frac (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d750f57c8e28047d
  have hInt18 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G016082P06AtanSeries.lo) = q11EdgeS000G016082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869 : Int) * ((455 * 2 ^ 481 : Nat) : Int) = (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869 : Int) * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G016082P06AtanSeries.hi) = q11EdgeS000G016082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G016082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_aa846e0e6b38862a : q11EdgeS000G016082P06AtanPositive.lo = N3.frac (83995124555780342220921348830739998068101401439552767309628129625399456494217120853668942604446209016722115373798918144824371145999324495262441611397142047495711) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_176a102eb7a3237c : q11EdgeS000G016082P06AtanPositive.hi = N3.frac (83995124555829622092709877470693146269635683932534752193260585177794792504929183497887172269417308127776506849354106560802948257505518330590156164836106160695777) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS000G016082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G016082P06AtanPositive_exact : atanP q11EdgeS000G016082P06AtanMagnitude = q11EdgeS000G016082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G016082P06AtanMagnitude q11EdgeS000G016082P06AtanReduced q11EdgeS000G016082P06AtanShifted q11EdgeS000G016082P06AtanPositive
    q11EdgeS000G016082P06AtanReduced_exact q11EdgeS000G016082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P06AtanMagnitude = N3.frac (7031078834918984033961) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (1 : Int) * 144911394650000000000 < (7031078834918984033961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6886167440268984033960 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G016082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G016082P06AtanShifted.lo = N3.frac (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_c217f9d26e2f0c8d
  have hBridge24 : q11EdgeS000G016082P06AtanShifted.hi = N3.frac (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869) (((455 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d750f57c8e28047d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 481 : Nat) : Int) - (58540765662328829164051237427042409196206137584171309906405157756121276498961657642336881224145548109975990154416942558891927244657333157558762869 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) = (83995124555780342220921348830739998068101401439552767309628129625399456494217120853668942604446209016722115373798918144824371145999324495262441611397142047495711 : Int) * 100000000000000000000 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P06AtanShifted.hi) = N3.frac (83995124555780342220921348830739998068101401439552767309628129625399456494217120853668942604446209016722115373798918144824371145999324495262441611397142047495711) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 481 : Nat) : Int) - (58540765659745144636228782972604557420391815011676327530571993639822302596950231847443603176938720607874903129767968604011516117523797938103370379 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) = (83995124555829622092709877470693146269635683932534752193260585177794792504929183497887172269417308127776506849354106560802948257505518330590156164836106160695777 : Int) * 200000000000000000000 * ((455 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P06AtanShifted.lo) = N3.frac (83995124555829622092709877470693146269635683932534752193260585177794792504929183497887172269417308127776506849354106560802948257505518330590156164836106160695777) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G016082P06AtanPositive.lo = N3.frac (83995124555780342220921348830739998068101401439552767309628129625399456494217120853668942604446209016722115373798918144824371145999324495262441611397142047495711) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aa846e0e6b38862a
  have hBridge46 : q11EdgeS000G016082P06AtanPositive.hi = N3.frac (83995124555829622092709877470693146269635683932534752193260585177794792504929183497887172269417308127776506849354106560802948257505518330590156164836106160695777) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_176a102eb7a3237c
  have hInt47 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (83995124555780342220921348830739998068101401439552767309628129625399456494217120853668942604446209016722115373798918144824371145999324495262441611397142047495711 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) = (83995124555780342220921348830739998068101401439552767309628129625399456494217120853668942604446209016722115373798918144824371145999324495262441611397142047495711 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G016082P06AtanShifted.hi) = q11EdgeS000G016082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (83995124555829622092709877470693146269635683932534752193260585177794792504929183497887172269417308127776506849354106560802948257505518330590156164836106160695777 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) = (83995124555829622092709877470693146269635683932534752193260585177794792504929183497887172269417308127776506849354106560802948257505518330590156164836106160695777 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G016082P06AtanShifted.lo) = q11EdgeS000G016082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G016082P06AtanValue_exact : atanI q11EdgeS000G016082P06AtanArgument = q11EdgeS000G016082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G016082P06AtanArgument q11EdgeS000G016082P06AtanMagnitude q11EdgeS000G016082P06AtanPositive q11EdgeS000G016082P06AtanValue
    q11EdgeS000G016082P06AtanMagnitude_exact q11EdgeS000G016082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P06AtanArgument = N3.frac (7031078834918984033961) (144911394650000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (144911394650000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 144911394649999999999 rfl
  have hInt7 : (0 : Int) * 144911394650000000000 ≤ (7031078834918984033961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031078834918984033961 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G016082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G016082P06AtanPositive.lo = N3.frac (83995124555780342220921348830739998068101401439552767309628129625399456494217120853668942604446209016722115373798918144824371145999324495262441611397142047495711) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_aa846e0e6b38862a
  have hBridge10 : q11EdgeS000G016082P06AtanPositive.hi = N3.frac (83995124555829622092709877470693146269635683932534752193260585177794792504929183497887172269417308127776506849354106560802948257505518330590156164836106160695777) (((8678436279296875 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_176a102eb7a3237c
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1704450964883 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) ≤ (83995124555780342220921348830739998068101401439552767309628129625399456494217120853668942604446209016722115373798918144824371145999324495262441611397142047495711 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 535674956403741576153490243721783898697793908317660330515482918643787121191808280825253112792200644512744053582722407597941952807215575722486236302705988468736 rfl
  have hInt13 : (83995124555780342220921348830739998068101401439552767309628129625399456494217120853668942604446209016722115373798918144824371145999324495262441611397142047495711 : Int) * 1099511627776 < ((1704450964883 : Int)+1) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 53648116791405724415005061527666867724669979335111976572900823257715166017655289388956976382976874630058531797103923612048848701721446908040713763697294011531263 rfl
  have hBridge14 : (rdn q11EdgeS000G016082P06AtanPositive.lo) = N3.frac (1704450964883) 1099511627776 := root129_rdn_cert (1704450964883 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1704450964885 : Int)-1) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) < (83995124555829622092709877470693146269635683932534752193260585177794792504929183497887172269417308127776506849354106560802948257505518330590156164836106160695777 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 535675255391980943876345917058976802171516311035167545264329750775004765213164516427335208263692330765196777880404204462594285630476149519657004155601999101951 rfl
  have hInt17 : (83995124555829622092709877470693146269635683932534752193260585177794792504929183497887172269417308127776506849354106560802948257505518330590156164836106160695777 : Int) * 1099511627776 ≤ (1704450964885 : Int) * ((8678436279296875 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 53648116492417485047282205854329674821196256932394469358151976425583948373633933153354894287505382943806079072806241815184196368898186334243542995844398000898048 rfl
  have hBridge18 : (rup q11EdgeS000G016082P06AtanPositive.hi) = N3.frac (1704450964885) 1099511627776 := root129_rup_cert (1704450964885 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G016082P06AtanValue.lo = N3.frac (1704450964883) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G016082P06AtanValue.hi = N3.frac (1704450964885) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1704450964883 : Int) * 1099511627776 = (1704450964883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G016082P06AtanPositive.lo) = q11EdgeS000G016082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1704450964885 : Int) * 1099511627776 = (1704450964885 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G016082P06AtanPositive.hi) = q11EdgeS000G016082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G016082P06 : EV := ⟨⟨((-969429551599 : Rat) / 1099511627776), ((-969429551597 : Rat) / 1099511627776)⟩, ⟨((749766709065 : Rat) / 2199023255552), ((749766709067 : Rat) / 2199023255552)⟩, ⟨((1704450964883 : Rat) / 1099511627776), ((1704450964885 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G016082P06AtU_exact : edge q11EdgeS000G016082P06U q11EdgeS000G016082Y = q11EdgeS000G016082P06 := by
  refine q11Edge082_exact q11EdgeS000G016082P06U q11EdgeS000G016082Y q11EdgeS000G016082P06LogArgument q11EdgeS000G016082P06AtanArgument q11EdgeS000G016082P06LogValue q11EdgeS000G016082P06AtanValue q11EdgeS000G016082P06
    q11EdgeS000G016082P06LogArgument_exact q11EdgeS000G016082P06AtanArgument_exact q11EdgeS000G016082P06LogValue_exact q11EdgeS000G016082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G016082P06U = N3.frac (7031078834918984033961) (5000800873831521445000) := rfl
  have hBridge5 : q11EdgeS000G016082Y = N3.frac (28982278930000000) (1000160174766304289) := rfl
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
  have hInt17 : 0 < (5000800873831521445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5000800873831521444999 rfl
  have hInt18 : (0 : Int) * 5000800873831521445000 ≤ (7031078834918984033961 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7031078834918984033961 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G016082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1000160174766304289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000160174766304288 rfl
  have hInt22 : (0 : Int) * 1000160174766304289 ≤ (28982278930000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28982278930000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G016082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G016082P06LogValue.lo = N3.frac (749766709065) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G016082P06LogValue.hi = N3.frac (749766709067) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (749766709065 : Int) * (2199023255552 : Int) = (749766709065 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P06LogValue.lo) = N3.frac (749766709065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (749766709067 : Int) * (2199023255552 : Int) = (749766709067 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P06LogValue.hi) = N3.frac (749766709067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G016082P06AtanValue.lo = N3.frac (1704450964883) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G016082P06AtanValue.hi = N3.frac (1704450964885) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((749766709065 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449256546487 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1449256546487) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7031078834918984033961 : Int) * (-1449256546487 : Int) * (10996877417940278691941203312640000 : Int) = (-10189837030372526383493010783245007 : Int) * 5000800873831521445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P06LogValue.lo) - (1 : Rat))) = N3.frac (-10189837030372526383493010783245007) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28982278930000000 : Int) * (1704450964883 : Int) * (8591310482765842728079065088 : Int) = (385928697552708912618671875 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G016082Y * q11EdgeS000G016082P06AtanValue.lo) = N3.frac (385928697552708912618671875) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (10996877417940278691941203312640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-10189837030372526383493010783245007 : Int) * 8591310482765842728079065088 + (385928697552708912618671875 : Int) * 10996877417940278691941203312640000) * (10996877417940278691941203312640000 : Int) = (-9695848297505058975341110783245007 : Int) * 10996877417940278691941203312640000 * 8591310482765842728079065088 := rfl
  have hBridge57 : ((q11EdgeS000G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P06AtanValue.lo)) = N3.frac (-9695848297505058975341110783245007) (10996877417940278691941203312640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((749766709067 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1449256546485 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1449256546485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5000800873831521445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2199375483588055738388240662528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7031078834918984033961 : Int) * (-1449256546485 : Int) * (2199375483588055738388240662528000 : Int) = (-2037967406071692845164634563035417 : Int) * 5000800873831521445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2037967406071692845164634563035417) (2199375483588055738388240662528000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1000160174766304289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28982278930000000 : Int) * (1704450964885 : Int) * (8591310482765842728079065088 : Int) = (385928697553161760726953125 : Int) * 1000160174766304289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G016082Y * q11EdgeS000G016082P06AtanValue.hi) = N3.frac (385928697553161760726953125) (8591310482765842728079065088) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2199375483588055738388240662528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8591310482765842728079065088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2199375483588055738388240662528000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2037967406071692845164634563035417 : Int) * 8591310482765842728079065088 + (385928697553161760726953125 : Int) * 2199375483588055738388240662528000) * (2199375483588055738388240662528000 : Int) = (-1939169659498083434418534563035417 : Int) * 2199375483588055738388240662528000 * 8591310482765842728079065088 := rfl
  have hBridge77 : ((q11EdgeS000G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P06AtanValue.hi)) = N3.frac (-1939169659498083434418534563035417) (2199375483588055738388240662528000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (10996877417940278691941203312640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-969429551599 : Int) * 10996877417940278691941203312640000 ≤ (-9695848297505058975341110783245007 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4067576917471620107424654916845568 rfl
  have hInt80 : (-9695848297505058975341110783245007 : Int) * 1099511627776 < ((-969429551599 : Int)+1) * 10996877417940278691941203312640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6929300500468658584516548395794431 rfl
  have hBridge81 : (rdn ((q11EdgeS000G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P06AtanValue.lo))) = N3.frac (-969429551599) 1099511627776 := root129_rdn_cert (-969429551599 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2199375483588055738388240662528000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-969429551597 : Int)-1) * 2199375483588055738388240662528000 < (-1939169659498083434418534563035417 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833906484559459243041255910801407 rfl
  have hInt84 : (-1939169659498083434418534563035417 : Int) * 1099511627776 ≤ (-969429551597 : Int) * 2199375483588055738388240662528000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 365468999028596495346984751726592 rfl
  have hBridge85 : (rup ((q11EdgeS000G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P06AtanValue.hi))) = N3.frac (-969429551597) 1099511627776 := root129_rup_cert (-969429551597 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G016082P06.g.lo = N3.frac (-969429551599) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-969429551599 : Int) * 1099511627776 = (-969429551599 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P06AtanValue.lo))) = q11EdgeS000G016082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G016082P06.g.hi = N3.frac (-969429551597) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-969429551597 : Int) * 1099511627776 = (-969429551597 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G016082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G016082Y * q11EdgeS000G016082P06AtanValue.hi))) = q11EdgeS000G016082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G016082P06.l.lo = N3.frac (749766709065) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (749766709065 : Int) * 2199023255552 = (749766709065 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P06LogValue.lo) = q11EdgeS000G016082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G016082P06.l.hi = N3.frac (749766709067) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (749766709067 : Int) * 2199023255552 = (749766709067 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G016082P06LogValue.hi) = q11EdgeS000G016082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G016082P06.a.lo = N3.frac (1704450964883) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1704450964883 : Int) * 1099511627776 = (1704450964883 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G016082P06AtanValue.lo = q11EdgeS000G016082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G016082P06.a.hi = N3.frac (1704450964885) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1704450964885 : Int) * 1099511627776 = (1704450964885 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G016082P06AtanValue.hi = q11EdgeS000G016082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G016082P06_exact : edge (q11EdgeS000G016082X - pinnedEdge 6) q11EdgeS000G016082Y = q11EdgeS000G016082P06 := by
  rw [q11EdgeS000G016082P06U_exact]
  exact q11EdgeS000G016082P06AtU_exact

end Li2Lean.P0.Q11Data
end
