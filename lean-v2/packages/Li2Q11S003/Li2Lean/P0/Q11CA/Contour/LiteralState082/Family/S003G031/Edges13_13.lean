/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G031.Coordinates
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
def q11EdgeS003G031082F04U : Rat := ((8841291573735113180221 : Rat) / 1297885322022877645000)
def q11EdgeS003G031082F04LogArgument : Rat := ((78482330963324730083199331543000632425608841 : Rat) / 1684506309122428803295376766640746025000000)
def q11EdgeS003G031082F04AtanArgument : Rat := ((8841291573735113180221 : Rat) / 560262680825000000000)
theorem q11EdgeS003G031082F04U_exact : q11EdgeS003G031082X + frequencyEdge 4 = q11EdgeS003G031082F04U := by
  have hBridge1 : q11EdgeS003G031082X = N3.frac (3000807624632163777721) (1297885322022877645000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3000807624632163777721 : Int) * 2 + (9 : Int) * 1297885322022877645000) * (1297885322022877645000 : Int) = (8841291573735113180221 : Int) * 1297885322022877645000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G031082X + frequencyEdge 4) = N3.frac (8841291573735113180221) (1297885322022877645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G031082F04U = N3.frac (8841291573735113180221) (1297885322022877645000) := rfl
  have hInt9 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8841291573735113180221 : Int) * 1297885322022877645000 = (8841291573735113180221 : Int) * 1297885322022877645000 := rfl
  have hBridge12 : (q11EdgeS003G031082X + frequencyEdge 4) = q11EdgeS003G031082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G031082F04LogArgument_exact : q11EdgeS003G031082F04U ^ 2 + q11EdgeS003G031082Y ^ 2 = q11EdgeS003G031082F04LogArgument := by
  have hBridge1 : q11EdgeS003G031082F04U = N3.frac (8841291573735113180221) (1297885322022877645000) := rfl
  have hInt2 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8841291573735113180221 : Int) * (8841291573735113180221 : Int) * (1684506309122428803295376766640746025000000 : Int) = (78168436691799514260518706543000632425608841 : Int) * 1297885322022877645000 * 1297885322022877645000 := rfl
  have hBridge6 : (q11EdgeS003G031082F04U * q11EdgeS003G031082F04U) = N3.frac (78168436691799514260518706543000632425608841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04U ^ 2) = (q11EdgeS003G031082F04U * q11EdgeS003G031082F04U) := pow_two q11EdgeS003G031082F04U
  have hBridge8 : (q11EdgeS003G031082F04U ^ 2) = N3.frac (78168436691799514260518706543000632425608841) (1684506309122428803295376766640746025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt10 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (112052536165000000 : Int) * (112052536165000000 : Int) * (67380252364897152131815070665629841 : Int) = (12555770861008632907225000000000000 : Int) * 259577064404575529 * 259577064404575529 := rfl
  have hBridge14 : (q11EdgeS003G031082Y * q11EdgeS003G031082Y) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G031082Y ^ 2) = (q11EdgeS003G031082Y * q11EdgeS003G031082Y) := pow_two q11EdgeS003G031082Y
  have hBridge16 : (q11EdgeS003G031082Y ^ 2) = N3.frac (12555770861008632907225000000000000) (67380252364897152131815070665629841) := hBridge15.trans hBridge14
  have hInt17 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67380252364897152131815070665629841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((78168436691799514260518706543000632425608841 : Int) * 67380252364897152131815070665629841 + (12555770861008632907225000000000000 : Int) * 1684506309122428803295376766640746025000000) * (1684506309122428803295376766640746025000000 : Int) = (78482330963324730083199331543000632425608841 : Int) * 1684506309122428803295376766640746025000000 * 67380252364897152131815070665629841 := rfl
  have hBridge21 : ((q11EdgeS003G031082F04U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = N3.frac (78482330963324730083199331543000632425608841) (1684506309122428803295376766640746025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G031082F04LogArgument = N3.frac (78482330963324730083199331543000632425608841) (1684506309122428803295376766640746025000000) := rfl
  have hInt23 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (78482330963324730083199331543000632425608841 : Int) * 1684506309122428803295376766640746025000000 = (78482330963324730083199331543000632425608841 : Int) * 1684506309122428803295376766640746025000000 := rfl
  have hBridge26 : ((q11EdgeS003G031082F04U ^ 2) + (q11EdgeS003G031082Y ^ 2)) = q11EdgeS003G031082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G031082F04AtanArgument_exact : q11EdgeS003G031082F04U / q11EdgeS003G031082Y = q11EdgeS003G031082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G031082F04U = N3.frac (8841291573735113180221) (1297885322022877645000) := rfl
  have hBridge2 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
  have hInt3 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (112052536165000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8841291573735113180221 : Int) * 259577064404575529 * (560262680825000000000 : Int) = (8841291573735113180221 : Int) * 1297885322022877645000 * (112052536165000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G031082F04U / q11EdgeS003G031082Y) = N3.frac (8841291573735113180221) (560262680825000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G031082F04AtanArgument = N3.frac (8841291573735113180221) (560262680825000000000) := rfl
  have hInt10 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8841291573735113180221 : Int) * 560262680825000000000 = (8841291573735113180221 : Int) * 560262680825000000000 := rfl
  have hBridge13 : (q11EdgeS003G031082F04U / q11EdgeS003G031082Y) = q11EdgeS003G031082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G031082F04LogK : Int := 6
def q11EdgeS003G031082F04LogDown : Rat := ((800422160429 : Rat) / 1099511627776)
def q11EdgeS003G031082F04LogUp : Rat := ((400211080215 : Rat) / 549755813888)
def q11EdgeS003G031082F04LogY : Rat := ((-299089467347 : Rat) / 1899933788205)
theorem q11EdgeS003G031082F04LogK_exact : logRed q11EdgeS003G031082F04LogArgument = q11EdgeS003G031082F04LogK := by
  have hBridge1 : q11EdgeS003G031082F04LogArgument = N3.frac (78482330963324730083199331543000632425608841) (1684506309122428803295376766640746025000000) := rfl
  have hInt2 : (1684506309122428803295376766640746025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (599850616388467511691854618648787981392761 : Int) * 78482330963324730083199331543000632425608841 + (-27947461133867723820900646281317195614082263 : Int) * 1684506309122428803295376766640746025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G031082F04LogArgument.num = (78482330963324730083199331543000632425608841 : Int) ∧ q11EdgeS003G031082F04LogArgument.den = (1684506309122428803295376766640746025000000 : Nat) := N3.canonical hInt2 (599850616388467511691854618648787981392761) (-27947461133867723820900646281317195614082263) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 78482330963324730083199331543000632425608841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (78482330963324730083199331543000632425608841 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 78482330963324730083199331543000632425608841 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1684506309122428803295376766640746025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1684506309122428803295376766640746025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1684506309122428803295376766640746025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (53904201891917721705452056532503872800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (78482330963324730083199331543000632425608841 : Int) * 1 * (53904201891917721705452056532503872800000000 : Int) = (78482330963324730083199331543000632425608841 : Int) * 1684506309122428803295376766640746025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G031082F04LogArgument / pow2z (5 : Int)) = N3.frac (78482330963324730083199331543000632425608841) (53904201891917721705452056532503872800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (53904201891917721705452056532503872800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53904201891917721705452056532503872799999999 rfl
  have hInt41 : (4 : Int) * 53904201891917721705452056532503872800000000 < (78482330963324730083199331543000632425608841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19830185322303303427789768498986406076826522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G031082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G031082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G031082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 78482330963324730083199331543000632425608841 : Int) - (Nat.log2 1684506309122428803295376766640746025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G031082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G031082F04LogDown_exact : rdn (q11EdgeS003G031082F04LogArgument / pow2z q11EdgeS003G031082F04LogK) = q11EdgeS003G031082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G031082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G031082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F04LogArgument = N3.frac (78482330963324730083199331543000632425608841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (107808403783835443410904113065007745600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78482330963324730083199331543000632425608841 : Int) * 1 * (107808403783835443410904113065007745600000000 : Int) = (78482330963324730083199331543000632425608841 : Int) * 1684506309122428803295376766640746025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F04LogArgument / pow2z q11EdgeS003G031082F04LogK) = N3.frac (78482330963324730083199331543000632425608841) (107808403783835443410904113065007745600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (107808403783835443410904113065007745600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (800422160429 : Int) * 107808403783835443410904113065007745600000000 ≤ (78482330963324730083199331543000632425608841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80396207875289979064142442907805133366767616 rfl
  have hInt18 : (78482330963324730083199331543000632425608841 : Int) * 1099511627776 < ((800422160429 : Int)+1) * 107808403783835443410904113065007745600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27412195908545464346761670157202612233232383 rfl
  have hBridge19 : (rdn (q11EdgeS003G031082F04LogArgument / pow2z q11EdgeS003G031082F04LogK)) = N3.frac (800422160429) 1099511627776 := root129_rdn_cert (800422160429 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082F04LogDown = N3.frac (800422160429) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (800422160429 : Int) * 1099511627776 = (800422160429 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G031082F04LogArgument / pow2z q11EdgeS003G031082F04LogK)) = q11EdgeS003G031082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082F04LogUp_exact : rup (q11EdgeS003G031082F04LogArgument / pow2z q11EdgeS003G031082F04LogK) = q11EdgeS003G031082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G031082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G031082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G031082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F04LogArgument = N3.frac (78482330963324730083199331543000632425608841) (1684506309122428803295376766640746025000000) := rfl
  have hInt10 : (1684506309122428803295376766640746025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (107808403783835443410904113065007745600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78482330963324730083199331543000632425608841 : Int) * 1 * (107808403783835443410904113065007745600000000 : Int) = (78482330963324730083199331543000632425608841 : Int) * 1684506309122428803295376766640746025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F04LogArgument / pow2z q11EdgeS003G031082F04LogK) = N3.frac (78482330963324730083199331543000632425608841) (107808403783835443410904113065007745600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (107808403783835443410904113065007745600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((800422160430 : Int)-1) * 107808403783835443410904113065007745600000000 < (78482330963324730083199331543000632425608841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80396207875289979064142442907805133366767615 rfl
  have hInt18 : (78482330963324730083199331543000632425608841 : Int) * 1099511627776 ≤ (800422160430 : Int) * 107808403783835443410904113065007745600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27412195908545464346761670157202612233232384 rfl
  have hBridge19 : (rup (q11EdgeS003G031082F04LogArgument / pow2z q11EdgeS003G031082F04LogK)) = N3.frac (800422160430) 1099511627776 := root129_rup_cert (800422160430 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G031082F04LogUp = N3.frac (400211080215) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (800422160430 : Int) * 549755813888 = (400211080215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G031082F04LogArgument / pow2z q11EdgeS003G031082F04LogK)) = q11EdgeS003G031082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G031082F04LogY_exact : logCoordinate q11EdgeS003G031082F04LogDown = q11EdgeS003G031082F04LogY := by
  have hBridge1 : q11EdgeS003G031082F04LogDown = N3.frac (800422160429) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((800422160429 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-299089467347 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G031082F04LogDown - (1 : Rat)) = N3.frac (-299089467347) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((800422160429 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1899933788205 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G031082F04LogDown + (1 : Rat)) = N3.frac (1899933788205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-299089467347 : Int) * 1099511627776 * (1899933788205 : Int) = (-299089467347 : Int) * 1099511627776 * (1899933788205 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G031082F04LogDown - (1 : Rat)) / (q11EdgeS003G031082F04LogDown + (1 : Rat))) = N3.frac (-299089467347) (1899933788205) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G031082F04LogDown = ((q11EdgeS003G031082F04LogDown - (1 : Rat)) / (q11EdgeS003G031082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G031082F04LogDown = N3.frac (-299089467347) (1899933788205) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hInt23 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-299089467347 : Int) * 1899933788205 = (-299089467347 : Int) * 1899933788205 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G031082F04LogDown = q11EdgeS003G031082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G031082F04LogH0 : Rat := ((4326226899287415918445493464149789115285117253719491475167301741203020684969208212292793095190060668609434755573080492108788 : Rat) / 4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375)
def q11EdgeS003G031082F04LogH1 : Rat := ((402169613815724617041379938662951349955560190043137793057273901218526764387511017839055556947198957 : Rat) / 1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375)
def q11EdgeS003G031082F04LogH2 : Rat := ((67039002778215304266297264163232890464655560519452584679314347719273490848 : Rat) / 329252315275717165119779931980055132405827849100364047348277546037326359375)
def q11EdgeS003G031082F04LogH3 : Rat := ((13286526638048824822323071400532211382103724883797 : Rat) / 91211984557033570110353732884370058583009180704375)
def q11EdgeS003G031082F04LogH4 : Rat := ((409215383641355852336444 : Rat) / 3609748399563001797122025)
def q11EdgeS003G031082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082F04LogP1 : Rat := ((89454509477912179218409 : Rat) / 3609748399563001797122025)
def q11EdgeS003G031082F04LogP2 : Rat := ((8002109265933879902605612757650683254124491281 : Rat) / 13030283508147652872907676126338579797572740100625)
def q11EdgeS003G031082F04LogP3 : Rat := ((715824759172771130778836606721686810299454824019810473219287315191929 : Rat) / 47036045039388166445682847425722161772261121300052006764039649433903765625)
def q11EdgeS003G031082F04LogP4 : Rat := ((64033752703944858267947474650488132972716188753622544164951787193015780733646914827045020961 : Rat) / 169788288302704703653537225842147731879531435780438992868653714644804698020834775369113935125390625)
def q11EdgeS003G031082F04LogP5 : Rat := ((5728107938161319957708808787646198562607224094877630609863591426909505190661464786060931606836546268032260002071049 : Rat) / 612893001965229842827820695668025666892466752549649432869772237609516906768934530261488276616363520081111845135628916015625)
def q11EdgeS003G031082F04LogP6 : Rat := ((512405085844755787133686256244456343976101245883552831473470518525935469733310719098579887397472803114615349752783325148918415198106741041 : Rat) / 2212389532947352140364684590441619671381942551468299227763678528111184850173396643654317262734235369499401681483295730552750264079009073554931640625)
theorem q11EdgeS003G031082F04LogH6_exact : hsum (q11EdgeS003G031082F04LogY ^ 2) 6 0 = q11EdgeS003G031082F04LogH6 := by
  have hBridge1 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hInt2 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299089467347 : Int) * (-299089467347 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1899933788205 * 1899933788205 := rfl
  have hBridge6 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04LogY ^ 2) = (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) := pow_two q11EdgeS003G031082F04LogY
  have hBridge8 : (q11EdgeS003G031082F04LogY ^ 2) = N3.frac (89454509477912179218409) (3609748399563001797122025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G031082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G031082F04LogH5_exact : hsum (q11EdgeS003G031082F04LogY ^ 2) 5 1 = q11EdgeS003G031082F04LogH5 := by
  have hBridge1 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hInt2 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299089467347 : Int) * (-299089467347 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1899933788205 * 1899933788205 := rfl
  have hBridge6 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04LogY ^ 2) = (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) := pow_two q11EdgeS003G031082F04LogY
  have hBridge8 : (q11EdgeS003G031082F04LogY ^ 2) = N3.frac (89454509477912179218409) (3609748399563001797122025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89454509477912179218409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3609748399563001797122025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH6)) = q11EdgeS003G031082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F04LogY ^ 2) 5 0 q11EdgeS003G031082F04LogH6 q11EdgeS003G031082F04LogH5 q11EdgeS003G031082F04LogH6_exact hBridge32
theorem q11EdgeS003G031082F04LogH4_exact : hsum (q11EdgeS003G031082F04LogY ^ 2) 4 2 = q11EdgeS003G031082F04LogH4 := by
  have hBridge1 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hInt2 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299089467347 : Int) * (-299089467347 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1899933788205 * 1899933788205 := rfl
  have hBridge6 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04LogY ^ 2) = (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) := pow_two q11EdgeS003G031082F04LogY
  have hBridge8 : (q11EdgeS003G031082F04LogY ^ 2) = N3.frac (89454509477912179218409) (3609748399563001797122025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F04LogH4 = N3.frac (409215383641355852336444) (3609748399563001797122025) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89454509477912179218409 : Int) * (1 : Int) * (3609748399563001797122025 : Int) = (8132228134355652656219 : Int) * 3609748399563001797122025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH5) = N3.frac (8132228134355652656219) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3609748399563001797122025 + (8132228134355652656219 : Int) * 9) * (3609748399563001797122025 : Int) = (409215383641355852336444 : Int) * 9 * 3609748399563001797122025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH5)) = N3.frac (409215383641355852336444) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (409215383641355852336444 : Int) * 3609748399563001797122025 = (409215383641355852336444 : Int) * 3609748399563001797122025 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH5)) = q11EdgeS003G031082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F04LogY ^ 2) 4 1 q11EdgeS003G031082F04LogH5 q11EdgeS003G031082F04LogH4 q11EdgeS003G031082F04LogH5_exact hBridge32
theorem q11EdgeS003G031082F04LogH3_exact : hsum (q11EdgeS003G031082F04LogY ^ 2) 3 3 = q11EdgeS003G031082F04LogH3 := by
  have hBridge1 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hInt2 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299089467347 : Int) * (-299089467347 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1899933788205 * 1899933788205 := rfl
  have hBridge6 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04LogY ^ 2) = (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) := pow_two q11EdgeS003G031082F04LogY
  have hBridge8 : (q11EdgeS003G031082F04LogY ^ 2) = N3.frac (89454509477912179218409) (3609748399563001797122025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F04LogH3 = N3.frac (13286526638048824822323071400532211382103724883797) (91211984557033570110353732884370058583009180704375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F04LogH4 = N3.frac (409215383641355852336444) (3609748399563001797122025) := rfl
  have hInt19 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13030283508147652872907676126338579797572740100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89454509477912179218409 : Int) * (409215383641355852336444 : Int) * (13030283508147652872907676126338579797572740100625 : Int) = (36606161414453135630770753456233083504426397596 : Int) * 3609748399563001797122025 * 3609748399563001797122025 := rfl
  have hBridge23 : ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH4) = N3.frac (36606161414453135630770753456233083504426397596) (13030283508147652872907676126338579797572740100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13030283508147652872907676126338579797572740100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (91211984557033570110353732884370058583009180704375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13030283508147652872907676126338579797572740100625 + (36606161414453135630770753456233083504426397596 : Int) * 7) * (91211984557033570110353732884370058583009180704375 : Int) = (13286526638048824822323071400532211382103724883797 : Int) * 7 * 13030283508147652872907676126338579797572740100625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH4)) = N3.frac (13286526638048824822323071400532211382103724883797) (91211984557033570110353732884370058583009180704375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (91211984557033570110353732884370058583009180704375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91211984557033570110353732884370058583009180704375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (13286526638048824822323071400532211382103724883797 : Int) * 91211984557033570110353732884370058583009180704375 = (13286526638048824822323071400532211382103724883797 : Int) * 91211984557033570110353732884370058583009180704375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH4)) = q11EdgeS003G031082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F04LogY ^ 2) 3 2 q11EdgeS003G031082F04LogH4 q11EdgeS003G031082F04LogH3 q11EdgeS003G031082F04LogH4_exact hBridge32
theorem q11EdgeS003G031082F04LogH2_exact : hsum (q11EdgeS003G031082F04LogY ^ 2) 2 4 = q11EdgeS003G031082F04LogH2 := by
  have hBridge1 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hInt2 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299089467347 : Int) * (-299089467347 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1899933788205 * 1899933788205 := rfl
  have hBridge6 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04LogY ^ 2) = (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) := pow_two q11EdgeS003G031082F04LogY
  have hBridge8 : (q11EdgeS003G031082F04LogY ^ 2) = N3.frac (89454509477912179218409) (3609748399563001797122025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F04LogH2 = N3.frac (67039002778215304266297264163232890464655560519452584679314347719273490848) (329252315275717165119779931980055132405827849100364047348277546037326359375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F04LogH3 = N3.frac (13286526638048824822323071400532211382103724883797) (91211984557033570110353732884370058583009180704375) := rfl
  have hInt19 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91211984557033570110353732884370058583009180704375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (329252315275717165119779931980055132405827849100364047348277546037326359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89454509477912179218409 : Int) * (13286526638048824822323071400532211382103724883797 : Int) * (329252315275717165119779931980055132405827849100364047348277546037326359375 : Int) = (1188539723071871242341277767221863983489990699379775209658838511808218973 : Int) * 3609748399563001797122025 * 91211984557033570110353732884370058583009180704375 := rfl
  have hBridge23 : ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH3) = N3.frac (1188539723071871242341277767221863983489990699379775209658838511808218973) (329252315275717165119779931980055132405827849100364047348277546037326359375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (329252315275717165119779931980055132405827849100364047348277546037326359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (329252315275717165119779931980055132405827849100364047348277546037326359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 329252315275717165119779931980055132405827849100364047348277546037326359375 + (1188539723071871242341277767221863983489990699379775209658838511808218973 : Int) * 5) * (329252315275717165119779931980055132405827849100364047348277546037326359375 : Int) = (67039002778215304266297264163232890464655560519452584679314347719273490848 : Int) * 5 * 329252315275717165119779931980055132405827849100364047348277546037326359375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH3)) = N3.frac (67039002778215304266297264163232890464655560519452584679314347719273490848) (329252315275717165119779931980055132405827849100364047348277546037326359375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (329252315275717165119779931980055132405827849100364047348277546037326359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (329252315275717165119779931980055132405827849100364047348277546037326359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (67039002778215304266297264163232890464655560519452584679314347719273490848 : Int) * 329252315275717165119779931980055132405827849100364047348277546037326359375 = (67039002778215304266297264163232890464655560519452584679314347719273490848 : Int) * 329252315275717165119779931980055132405827849100364047348277546037326359375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH3)) = q11EdgeS003G031082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F04LogY ^ 2) 2 3 q11EdgeS003G031082F04LogH3 q11EdgeS003G031082F04LogH2 q11EdgeS003G031082F04LogH3_exact hBridge32
theorem q11EdgeS003G031082F04LogH1_exact : hsum (q11EdgeS003G031082F04LogY ^ 2) 1 5 = q11EdgeS003G031082F04LogH1 := by
  have hBridge1 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hInt2 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299089467347 : Int) * (-299089467347 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1899933788205 * 1899933788205 := rfl
  have hBridge6 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04LogY ^ 2) = (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) := pow_two q11EdgeS003G031082F04LogY
  have hBridge8 : (q11EdgeS003G031082F04LogY ^ 2) = N3.frac (89454509477912179218409) (3609748399563001797122025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F04LogH1 = N3.frac (402169613815724617041379938662951349955560190043137793057273901218526764387511017839055556947198957) (1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F04LogH2 = N3.frac (67039002778215304266297264163232890464655560519452584679314347719273490848) (329252315275717165119779931980055132405827849100364047348277546037326359375) := rfl
  have hInt19 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (329252315275717165119779931980055132405827849100364047348277546037326359375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89454509477912179218409 : Int) * (67039002778215304266297264163232890464655560519452584679314347719273490848 : Int) * (1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375 : Int) = (5996941109413641849793078364606642236653506555446809697081900380649135672229875311123041654620832 : Int) * 3609748399563001797122025 * 329252315275717165119779931980055132405827849100364047348277546037326359375 := rfl
  have hBridge23 : ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH2) = N3.frac (5996941109413641849793078364606642236653506555446809697081900380649135672229875311123041654620832) (1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375 + (5996941109413641849793078364606642236653506555446809697081900380649135672229875311123041654620832 : Int) * 3) * (1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375 : Int) = (402169613815724617041379938662951349955560190043137793057273901218526764387511017839055556947198957 : Int) * 3 * 1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH2)) = N3.frac (402169613815724617041379938662951349955560190043137793057273901218526764387511017839055556947198957) (1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (402169613815724617041379938662951349955560190043137793057273901218526764387511017839055556947198957 : Int) * 1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375 = (402169613815724617041379938662951349955560190043137793057273901218526764387511017839055556947198957 : Int) * 1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH2)) = q11EdgeS003G031082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F04LogY ^ 2) 1 4 q11EdgeS003G031082F04LogH2 q11EdgeS003G031082F04LogH1 q11EdgeS003G031082F04LogH2_exact hBridge32
theorem q11EdgeS003G031082F04LogH0_exact : hsum (q11EdgeS003G031082F04LogY ^ 2) 0 6 = q11EdgeS003G031082F04LogH0 := by
  have hBridge1 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hInt2 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-299089467347 : Int) * (-299089467347 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1899933788205 * 1899933788205 := rfl
  have hBridge6 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04LogY ^ 2) = (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) := pow_two q11EdgeS003G031082F04LogY
  have hBridge8 : (q11EdgeS003G031082F04LogY ^ 2) = N3.frac (89454509477912179218409) (3609748399563001797122025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G031082F04LogH0 = N3.frac (4326226899287415918445493464149789115285117253719491475167301741203020684969208212292793095190060668609434755573080492108788) (4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G031082F04LogH1 = N3.frac (402169613815724617041379938662951349955560190043137793057273901218526764387511017839055556947198957) (1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375) := rfl
  have hInt19 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (89454509477912179218409 : Int) * (402169613815724617041379938662951349955560190043137793057273901218526764387511017839055556947198957 : Int) * (4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375 : Int) = (35975885530807018650748594473609447037849985871945445078896077936402337586666500462375158875516028041651839623678079999413 : Int) * 3609748399563001797122025 * 1188518018118932925574760580895034123156720050463072950080576002513632886145843427583797545877734375 := rfl
  have hBridge23 : ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH1) = N3.frac (35975885530807018650748594473609447037849985871945445078896077936402337586666500462375158875516028041651839623678079999413) (4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375 + (35975885530807018650748594473609447037849985871945445078896077936402337586666500462375158875516028041651839623678079999413 : Int) * 1) * (4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375 : Int) = (4326226899287415918445493464149789115285117253719491475167301741203020684969208212292793095190060668609434755573080492108788 : Int) * 1 * 4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH1)) = N3.frac (4326226899287415918445493464149789115285117253719491475167301741203020684969208212292793095190060668609434755573080492108788) (4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4326226899287415918445493464149789115285117253719491475167301741203020684969208212292793095190060668609434755573080492108788 : Int) * 4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375 = (4326226899287415918445493464149789115285117253719491475167301741203020684969208212292793095190060668609434755573080492108788 : Int) * 4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G031082F04LogY ^ 2) * q11EdgeS003G031082F04LogH1)) = q11EdgeS003G031082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G031082F04LogY ^ 2) 0 5 q11EdgeS003G031082F04LogH1 q11EdgeS003G031082F04LogH0 q11EdgeS003G031082F04LogH1_exact hBridge32
theorem q11EdgeS003G031082F04LogP0_exact : (q11EdgeS003G031082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G031082F04LogP0 := by
  have hBridge1 : q11EdgeS003G031082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G031082F04LogP1_exact : (q11EdgeS003G031082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G031082F04LogP1 := by
  have hBridge1 : q11EdgeS003G031082F04LogP1 = N3.frac (89454509477912179218409) (3609748399563001797122025) := rfl
  have hBridge2 : q11EdgeS003G031082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hInt4 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299089467347 : Int) * (-299089467347 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1899933788205 * 1899933788205 := rfl
  have hBridge8 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F04LogY ^ 2) = (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) := pow_two q11EdgeS003G031082F04LogY
  have hBridge10 : (q11EdgeS003G031082F04LogY ^ 2) = N3.frac (89454509477912179218409) (3609748399563001797122025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (89454509477912179218409 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1 * 3609748399563001797122025 := rfl
  have hBridge15 : (q11EdgeS003G031082F04LogP0 * (q11EdgeS003G031082F04LogY ^ 2)) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (89454509477912179218409 : Int) * 3609748399563001797122025 = (89454509477912179218409 : Int) * 3609748399563001797122025 := rfl
  have hBridge19 : (q11EdgeS003G031082F04LogP0 * (q11EdgeS003G031082F04LogY ^ 2)) = q11EdgeS003G031082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F04LogY ^ 2) 0 q11EdgeS003G031082F04LogP0 q11EdgeS003G031082F04LogP1 q11EdgeS003G031082F04LogP0_exact hBridge19
theorem q11EdgeS003G031082F04LogP2_exact : (q11EdgeS003G031082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G031082F04LogP2 := by
  have hBridge1 : q11EdgeS003G031082F04LogP2 = N3.frac (8002109265933879902605612757650683254124491281) (13030283508147652872907676126338579797572740100625) := rfl
  have hBridge2 : q11EdgeS003G031082F04LogP1 = N3.frac (89454509477912179218409) (3609748399563001797122025) := rfl
  have hBridge3 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hInt4 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299089467347 : Int) * (-299089467347 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1899933788205 * 1899933788205 := rfl
  have hBridge8 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F04LogY ^ 2) = (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) := pow_two q11EdgeS003G031082F04LogY
  have hBridge10 : (q11EdgeS003G031082F04LogY ^ 2) = N3.frac (89454509477912179218409) (3609748399563001797122025) := hBridge9.trans hBridge8
  have hInt11 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13030283508147652872907676126338579797572740100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (89454509477912179218409 : Int) * (89454509477912179218409 : Int) * (13030283508147652872907676126338579797572740100625 : Int) = (8002109265933879902605612757650683254124491281 : Int) * 3609748399563001797122025 * 3609748399563001797122025 := rfl
  have hBridge15 : (q11EdgeS003G031082F04LogP1 * (q11EdgeS003G031082F04LogY ^ 2)) = N3.frac (8002109265933879902605612757650683254124491281) (13030283508147652872907676126338579797572740100625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13030283508147652872907676126338579797572740100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13030283508147652872907676126338579797572740100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8002109265933879902605612757650683254124491281 : Int) * 13030283508147652872907676126338579797572740100625 = (8002109265933879902605612757650683254124491281 : Int) * 13030283508147652872907676126338579797572740100625 := rfl
  have hBridge19 : (q11EdgeS003G031082F04LogP1 * (q11EdgeS003G031082F04LogY ^ 2)) = q11EdgeS003G031082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F04LogY ^ 2) 1 q11EdgeS003G031082F04LogP1 q11EdgeS003G031082F04LogP2 q11EdgeS003G031082F04LogP1_exact hBridge19
theorem q11EdgeS003G031082F04LogP3_exact : (q11EdgeS003G031082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G031082F04LogP3 := by
  have hBridge1 : q11EdgeS003G031082F04LogP3 = N3.frac (715824759172771130778836606721686810299454824019810473219287315191929) (47036045039388166445682847425722161772261121300052006764039649433903765625) := rfl
  have hBridge2 : q11EdgeS003G031082F04LogP2 = N3.frac (8002109265933879902605612757650683254124491281) (13030283508147652872907676126338579797572740100625) := rfl
  have hBridge3 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hInt4 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299089467347 : Int) * (-299089467347 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1899933788205 * 1899933788205 := rfl
  have hBridge8 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F04LogY ^ 2) = (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) := pow_two q11EdgeS003G031082F04LogY
  have hBridge10 : (q11EdgeS003G031082F04LogY ^ 2) = N3.frac (89454509477912179218409) (3609748399563001797122025) := hBridge9.trans hBridge8
  have hInt11 : (13030283508147652872907676126338579797572740100625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (47036045039388166445682847425722161772261121300052006764039649433903765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8002109265933879902605612757650683254124491281 : Int) * (89454509477912179218409 : Int) * (47036045039388166445682847425722161772261121300052006764039649433903765625 : Int) = (715824759172771130778836606721686810299454824019810473219287315191929 : Int) * 13030283508147652872907676126338579797572740100625 * 3609748399563001797122025 := rfl
  have hBridge15 : (q11EdgeS003G031082F04LogP2 * (q11EdgeS003G031082F04LogY ^ 2)) = N3.frac (715824759172771130778836606721686810299454824019810473219287315191929) (47036045039388166445682847425722161772261121300052006764039649433903765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (47036045039388166445682847425722161772261121300052006764039649433903765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (47036045039388166445682847425722161772261121300052006764039649433903765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (715824759172771130778836606721686810299454824019810473219287315191929 : Int) * 47036045039388166445682847425722161772261121300052006764039649433903765625 = (715824759172771130778836606721686810299454824019810473219287315191929 : Int) * 47036045039388166445682847425722161772261121300052006764039649433903765625 := rfl
  have hBridge19 : (q11EdgeS003G031082F04LogP2 * (q11EdgeS003G031082F04LogY ^ 2)) = q11EdgeS003G031082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F04LogY ^ 2) 2 q11EdgeS003G031082F04LogP2 q11EdgeS003G031082F04LogP3 q11EdgeS003G031082F04LogP2_exact hBridge19
theorem q11EdgeS003G031082F04LogP4_exact : (q11EdgeS003G031082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G031082F04LogP4 := by
  have hBridge1 : q11EdgeS003G031082F04LogP4 = N3.frac (64033752703944858267947474650488132972716188753622544164951787193015780733646914827045020961) (169788288302704703653537225842147731879531435780438992868653714644804698020834775369113935125390625) := rfl
  have hBridge2 : q11EdgeS003G031082F04LogP3 = N3.frac (715824759172771130778836606721686810299454824019810473219287315191929) (47036045039388166445682847425722161772261121300052006764039649433903765625) := rfl
  have hBridge3 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hInt4 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299089467347 : Int) * (-299089467347 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1899933788205 * 1899933788205 := rfl
  have hBridge8 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F04LogY ^ 2) = (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) := pow_two q11EdgeS003G031082F04LogY
  have hBridge10 : (q11EdgeS003G031082F04LogY ^ 2) = N3.frac (89454509477912179218409) (3609748399563001797122025) := hBridge9.trans hBridge8
  have hInt11 : (47036045039388166445682847425722161772261121300052006764039649433903765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (169788288302704703653537225842147731879531435780438992868653714644804698020834775369113935125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (715824759172771130778836606721686810299454824019810473219287315191929 : Int) * (89454509477912179218409 : Int) * (169788288302704703653537225842147731879531435780438992868653714644804698020834775369113935125390625 : Int) = (64033752703944858267947474650488132972716188753622544164951787193015780733646914827045020961 : Int) * 47036045039388166445682847425722161772261121300052006764039649433903765625 * 3609748399563001797122025 := rfl
  have hBridge15 : (q11EdgeS003G031082F04LogP3 * (q11EdgeS003G031082F04LogY ^ 2)) = N3.frac (64033752703944858267947474650488132972716188753622544164951787193015780733646914827045020961) (169788288302704703653537225842147731879531435780438992868653714644804698020834775369113935125390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (169788288302704703653537225842147731879531435780438992868653714644804698020834775369113935125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (169788288302704703653537225842147731879531435780438992868653714644804698020834775369113935125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64033752703944858267947474650488132972716188753622544164951787193015780733646914827045020961 : Int) * 169788288302704703653537225842147731879531435780438992868653714644804698020834775369113935125390625 = (64033752703944858267947474650488132972716188753622544164951787193015780733646914827045020961 : Int) * 169788288302704703653537225842147731879531435780438992868653714644804698020834775369113935125390625 := rfl
  have hBridge19 : (q11EdgeS003G031082F04LogP3 * (q11EdgeS003G031082F04LogY ^ 2)) = q11EdgeS003G031082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F04LogY ^ 2) 3 q11EdgeS003G031082F04LogP3 q11EdgeS003G031082F04LogP4 q11EdgeS003G031082F04LogP3_exact hBridge19
theorem q11EdgeS003G031082F04LogP5_exact : (q11EdgeS003G031082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G031082F04LogP5 := by
  have hBridge1 : q11EdgeS003G031082F04LogP5 = N3.frac (5728107938161319957708808787646198562607224094877630609863591426909505190661464786060931606836546268032260002071049) (612893001965229842827820695668025666892466752549649432869772237609516906768934530261488276616363520081111845135628916015625) := rfl
  have hBridge2 : q11EdgeS003G031082F04LogP4 = N3.frac (64033752703944858267947474650488132972716188753622544164951787193015780733646914827045020961) (169788288302704703653537225842147731879531435780438992868653714644804698020834775369113935125390625) := rfl
  have hBridge3 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hInt4 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299089467347 : Int) * (-299089467347 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1899933788205 * 1899933788205 := rfl
  have hBridge8 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F04LogY ^ 2) = (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) := pow_two q11EdgeS003G031082F04LogY
  have hBridge10 : (q11EdgeS003G031082F04LogY ^ 2) = N3.frac (89454509477912179218409) (3609748399563001797122025) := hBridge9.trans hBridge8
  have hInt11 : (169788288302704703653537225842147731879531435780438992868653714644804698020834775369113935125390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (612893001965229842827820695668025666892466752549649432869772237609516906768934530261488276616363520081111845135628916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (64033752703944858267947474650488132972716188753622544164951787193015780733646914827045020961 : Int) * (89454509477912179218409 : Int) * (612893001965229842827820695668025666892466752549649432869772237609516906768934530261488276616363520081111845135628916015625 : Int) = (5728107938161319957708808787646198562607224094877630609863591426909505190661464786060931606836546268032260002071049 : Int) * 169788288302704703653537225842147731879531435780438992868653714644804698020834775369113935125390625 * 3609748399563001797122025 := rfl
  have hBridge15 : (q11EdgeS003G031082F04LogP4 * (q11EdgeS003G031082F04LogY ^ 2)) = N3.frac (5728107938161319957708808787646198562607224094877630609863591426909505190661464786060931606836546268032260002071049) (612893001965229842827820695668025666892466752549649432869772237609516906768934530261488276616363520081111845135628916015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (612893001965229842827820695668025666892466752549649432869772237609516906768934530261488276616363520081111845135628916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (612893001965229842827820695668025666892466752549649432869772237609516906768934530261488276616363520081111845135628916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5728107938161319957708808787646198562607224094877630609863591426909505190661464786060931606836546268032260002071049 : Int) * 612893001965229842827820695668025666892466752549649432869772237609516906768934530261488276616363520081111845135628916015625 = (5728107938161319957708808787646198562607224094877630609863591426909505190661464786060931606836546268032260002071049 : Int) * 612893001965229842827820695668025666892466752549649432869772237609516906768934530261488276616363520081111845135628916015625 := rfl
  have hBridge19 : (q11EdgeS003G031082F04LogP4 * (q11EdgeS003G031082F04LogY ^ 2)) = q11EdgeS003G031082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F04LogY ^ 2) 4 q11EdgeS003G031082F04LogP4 q11EdgeS003G031082F04LogP5 q11EdgeS003G031082F04LogP4_exact hBridge19
theorem q11EdgeS003G031082F04LogP6_exact : (q11EdgeS003G031082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G031082F04LogP6 := by
  have hBridge1 : q11EdgeS003G031082F04LogP6 = N3.frac (512405085844755787133686256244456343976101245883552831473470518525935469733310719098579887397472803114615349752783325148918415198106741041) (2212389532947352140364684590441619671381942551468299227763678528111184850173396643654317262734235369499401681483295730552750264079009073554931640625) := rfl
  have hBridge2 : q11EdgeS003G031082F04LogP5 = N3.frac (5728107938161319957708808787646198562607224094877630609863591426909505190661464786060931606836546268032260002071049) (612893001965229842827820695668025666892466752549649432869772237609516906768934530261488276616363520081111845135628916015625) := rfl
  have hBridge3 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hInt4 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-299089467347 : Int) * (-299089467347 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1899933788205 * 1899933788205 := rfl
  have hBridge8 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F04LogY ^ 2) = (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) := pow_two q11EdgeS003G031082F04LogY
  have hBridge10 : (q11EdgeS003G031082F04LogY ^ 2) = N3.frac (89454509477912179218409) (3609748399563001797122025) := hBridge9.trans hBridge8
  have hInt11 : (612893001965229842827820695668025666892466752549649432869772237609516906768934530261488276616363520081111845135628916015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2212389532947352140364684590441619671381942551468299227763678528111184850173396643654317262734235369499401681483295730552750264079009073554931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5728107938161319957708808787646198562607224094877630609863591426909505190661464786060931606836546268032260002071049 : Int) * (89454509477912179218409 : Int) * (2212389532947352140364684590441619671381942551468299227763678528111184850173396643654317262734235369499401681483295730552750264079009073554931640625 : Int) = (512405085844755787133686256244456343976101245883552831473470518525935469733310719098579887397472803114615349752783325148918415198106741041 : Int) * 612893001965229842827820695668025666892466752549649432869772237609516906768934530261488276616363520081111845135628916015625 * 3609748399563001797122025 := rfl
  have hBridge15 : (q11EdgeS003G031082F04LogP5 * (q11EdgeS003G031082F04LogY ^ 2)) = N3.frac (512405085844755787133686256244456343976101245883552831473470518525935469733310719098579887397472803114615349752783325148918415198106741041) (2212389532947352140364684590441619671381942551468299227763678528111184850173396643654317262734235369499401681483295730552750264079009073554931640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2212389532947352140364684590441619671381942551468299227763678528111184850173396643654317262734235369499401681483295730552750264079009073554931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2212389532947352140364684590441619671381942551468299227763678528111184850173396643654317262734235369499401681483295730552750264079009073554931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (512405085844755787133686256244456343976101245883552831473470518525935469733310719098579887397472803114615349752783325148918415198106741041 : Int) * 2212389532947352140364684590441619671381942551468299227763678528111184850173396643654317262734235369499401681483295730552750264079009073554931640625 = (512405085844755787133686256244456343976101245883552831473470518525935469733310719098579887397472803114615349752783325148918415198106741041 : Int) * 2212389532947352140364684590441619671381942551468299227763678528111184850173396643654317262734235369499401681483295730552750264079009073554931640625 := rfl
  have hBridge19 : (q11EdgeS003G031082F04LogP5 * (q11EdgeS003G031082F04LogY ^ 2)) = q11EdgeS003G031082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F04LogY ^ 2) 5 q11EdgeS003G031082F04LogP5 q11EdgeS003G031082F04LogP6 q11EdgeS003G031082F04LogP5_exact hBridge19
def q11EdgeS003G031082F04LogPositive : QI := ⟨((4223665052001 : Rat) / 1099511627776), ((4223665052167 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082F04LogPositive_exact : logPos q11EdgeS003G031082F04LogArgument q11EdgeS003G031082F04LogK = q11EdgeS003G031082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G031082F04LogArgument q11EdgeS003G031082F04LogK q11EdgeS003G031082F04LogDown q11EdgeS003G031082F04LogUp q11EdgeS003G031082F04LogY q11EdgeS003G031082F04LogH0 q11EdgeS003G031082F04LogP6 q11EdgeS003G031082F04LogPositive
    q11EdgeS003G031082F04LogDown_exact q11EdgeS003G031082F04LogUp_exact q11EdgeS003G031082F04LogY_exact q11EdgeS003G031082F04LogH0_exact q11EdgeS003G031082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F04LogDown = N3.frac (800422160429) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G031082F04LogUp = N3.frac (400211080215) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G031082F04LogY = N3.frac (-299089467347) (1899933788205) := rfl
  have hBridge7 : q11EdgeS003G031082F04LogH0 = N3.frac (4326226899287415918445493464149789115285117253719491475167301741203020684969208212292793095190060668609434755573080492108788) (4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375) := rfl
  have hBridge8 : q11EdgeS003G031082F04LogP6 = N3.frac (512405085844755787133686256244456343976101245883552831473470518525935469733310719098579887397472803114615349752783325148918415198106741041) (2212389532947352140364684590441619671381942551468299227763678528111184850173396643654317262734235369499401681483295730552750264079009073554931640625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (800422160429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 800422160428 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G031082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1899933788205 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1899933788204 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-299089467347 : Int) * 1 < (0 : Int) * 1899933788205 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 299089467346 rfl
  have hBridge16 : q11EdgeS003G031082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G031082F04LogY) = N3.frac (299089467347) (1899933788205) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-299089467347) (1899933788205))
  have hInt18 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8151192860916935514841646867195353068745230652840688525358973482858921811662469120839391414290471235393527917577829238944929408544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-299089467347 : Int) * (4326226899287415918445493464149789115285117253719491475167301741203020684969208212292793095190060668609434755573080492108788 : Int) * (8151192860916935514841646867195353068745230652840688525358973482858921811662469120839391414290471235393527917577829238944929408544921875 : Int) = (-1293928898930136640907911432445130266713004095451402159859495555487637099654863573310989584447274713103010524223101784116774039697745436 : Int) * 1899933788205 * 4290251013756608899794744869676179668247267267847546030088405663266618347382541711830417936314544640567782915949402412109375 := rfl
  have hBridge22 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogH0) = N3.frac (-1293928898930136640907911432445130266713004095451402159859495555487637099654863573310989584447274713103010524223101784116774039697745436) (8151192860916935514841646867195353068745230652840688525358973482858921811662469120839391414290471235393527917577829238944929408544921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8151192860916935514841646867195353068745230652840688525358973482858921811662469120839391414290471235393527917577829238944929408544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8151192860916935514841646867195353068745230652840688525358973482858921811662469120839391414290471235393527917577829238944929408544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1293928898930136640907911432445130266713004095451402159859495555487637099654863573310989584447274713103010524223101784116774039697745436 : Int) * (8151192860916935514841646867195353068745230652840688525358973482858921811662469120839391414290471235393527917577829238944929408544921875 : Int) = (-2587857797860273281815822864890260533426008190902804319718991110975274199309727146621979168894549426206021048446203568233548079395490872 : Int) * 1 * 8151192860916935514841646867195353068745230652840688525358973482858921811662469120839391414290471235393527917577829238944929408544921875 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogH0)) = N3.frac (-2587857797860273281815822864890260533426008190902804319718991110975274199309727146621979168894549426206021048446203568233548079395490872) (8151192860916935514841646867195353068745230652840688525358973482858921811662469120839391414290471235393527917577829238944929408544921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2212389532947352140364684590441619671381942551468299227763678528111184850173396643654317262734235369499401681483295730552750264079009073554931640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4203393626317753410867190084117735396144541339242848936773521856420102015820946836290179471489582081717096151181504860777389767812945844541788758132471923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (299089467347 : Int) * (512405085844755787133686256244456343976101245883552831473470518525935469733310719098579887397472803114615349752783325148918415198106741041 : Int) * (4203393626317753410867190084117735396144541339242848936773521856420102015820946836290179471489582081717096151181504860777389767812945844541788758132471923828125 : Int) = (153254964191201817907109938260769000541407133729054892753333954547429935247430143118039798505837378757469307548350072849493518254761134660802754288227 : Int) * 1899933788205 * 2212389532947352140364684590441619671381942551468299227763678528111184850173396643654317262734235369499401681483295730552750264079009073554931640625 := rfl
  have hBridge32 : ((-q11EdgeS003G031082F04LogY) * q11EdgeS003G031082F04LogP6) = N3.frac (153254964191201817907109938260769000541407133729054892753333954547429935247430143118039798505837378757469307548350072849493518254761134660802754288227) (4203393626317753410867190084117735396144541339242848936773521856420102015820946836290179471489582081717096151181504860777389767812945844541788758132471923828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1899933788205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-299089467347 : Int) * (-299089467347 : Int) * (3609748399563001797122025 : Int) = (89454509477912179218409 : Int) * 1899933788205 * 1899933788205 := rfl
  have hBridge37 : (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) = N3.frac (89454509477912179218409) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G031082F04LogY ^ 2) = (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogY) := pow_two q11EdgeS003G031082F04LogY
  have hBridge39 : (q11EdgeS003G031082F04LogY ^ 2) = N3.frac (89454509477912179218409) (3609748399563001797122025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3609748399563001797122025 - (89454509477912179218409 : Int) * 1) * (3609748399563001797122025 : Int) = (3520293890085089617903616 : Int) * 1 * 3609748399563001797122025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G031082F04LogY ^ 2)) = N3.frac (3520293890085089617903616) (3609748399563001797122025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4203393626317753410867190084117735396144541339242848936773521856420102015820946836290179471489582081717096151181504860777389767812945844541788758132471923828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3609748399563001797122025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4099227775027298539487879769158190570579233923740384209229781271230951947040502384725562055654135543746865730025472351421149746255033648590489858867200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3520293890085089617903616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (153254964191201817907109938260769000541407133729054892753333954547429935247430143118039798505837378757469307548350072849493518254761134660802754288227 : Int) * 3609748399563001797122025 * (4099227775027298539487879769158190570579233923740384209229781271230951947040502384725562055654135543746865730025472351421149746255033648590489858867200000000000 : Int) = (153254964191201817907109938260769000541407133729054892753333954547429935247430143118039798505837378757469307548350072849493518254761134660802754288227 : Int) * 4203393626317753410867190084117735396144541339242848936773521856420102015820946836290179471489582081717096151181504860777389767812945844541788758132471923828125 * (3520293890085089617903616 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G031082F04LogY) * q11EdgeS003G031082F04LogP6) / ((1 : Rat) - (q11EdgeS003G031082F04LogY ^ 2))) = N3.frac (153254964191201817907109938260769000541407133729054892753333954547429935247430143118039798505837378757469307548350072849493518254761134660802754288227) (4099227775027298539487879769158190570579233923740384209229781271230951947040502384725562055654135543746865730025472351421149746255033648590489858867200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4099227775027298539487879769158190570579233923740384209229781271230951947040502384725562055654135543746865730025472351421149746255033648590489858867200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2049613887513649269743939884579095285289616961870192104614890635615475973520251192362781027827067771873432865012736175710574873127516824295244929433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (153254964191201817907109938260769000541407133729054892753333954547429935247430143118039798505837378757469307548350072849493518254761134660802754288227 : Int) * (2049613887513649269743939884579095285289616961870192104614890635615475973520251192362781027827067771873432865012736175710574873127516824295244929433600000000000 : Int) = (153254964191201817907109938260769000541407133729054892753333954547429935247430143118039798505837378757469307548350072849493518254761134660802754288227 : Int) * 1 * 4099227775027298539487879769158190570579233923740384209229781271230951947040502384725562055654135543746865730025472351421149746255033648590489858867200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G031082F04LogY) * q11EdgeS003G031082F04LogP6) / ((1 : Rat) - (q11EdgeS003G031082F04LogY ^ 2)))) = N3.frac (153254964191201817907109938260769000541407133729054892753333954547429935247430143118039798505837378757469307548350072849493518254761134660802754288227) (2049613887513649269743939884579095285289616961870192104614890635615475973520251192362781027827067771873432865012736175710574873127516824295244929433600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G031082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G031082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G031082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G031082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((400211080215 : Int) * 1099511627776 - (800422160429 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G031082F04LogUp - q11EdgeS003G031082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (800422160429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (800422160429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (800422160429 : Int) = (1 : Int) * 1099511627776 * (800422160429 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G031082F04LogUp - q11EdgeS003G031082F04LogDown) / q11EdgeS003G031082F04LogDown) = N3.frac (1) (800422160429) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8151192860916935514841646867195353068745230652840688525358973482858921811662469120839391414290471235393527917577829238944929408544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2049613887513649269743939884579095285289616961870192104614890635615475973520251192362781027827067771873432865012736175710574873127516824295244929433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (2869459442519108977641515838410733399405463746618268946460846889861666362928351669307893438957894880622806011017830645994804822378523554013342901207040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2587857797860273281815822864890260533426008190902804319718991110975274199309727146621979168894549426206021048446203568233548079395490872 : Int) * 2049613887513649269743939884579095285289616961870192104614890635615475973520251192362781027827067771873432865012736175710574873127516824295244929433600000000000 - (153254964191201817907109938260769000541407133729054892753333954547429935247430143118039798505837378757469307548350072849493518254761134660802754288227 : Int) * 8151192860916935514841646867195353068745230652840688525358973482858921811662469120839391414290471235393527917577829238944929408544921875) * (2869459442519108977641515838410733399405463746618268946460846889861666362928351669307893438957894880622806011017830645994804822378523554013342901207040000000000 : Int) = (-911001999636214443759213857223136894591312501880490789975419774469890799799518023510878912978334303504296693340439198904246423924788132195880165638775046382833 : Int) * 8151192860916935514841646867195353068745230652840688525358973482858921811662469120839391414290471235393527917577829238944929408544921875 * 2049613887513649269743939884579095285289616961870192104614890635615475973520251192362781027827067771873432865012736175710574873127516824295244929433600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082F04LogY) * q11EdgeS003G031082F04LogP6) / ((1 : Rat) - (q11EdgeS003G031082F04LogY ^ 2))))) = N3.frac (-911001999636214443759213857223136894591312501880490789975419774469890799799518023510878912978334303504296693340439198904246423924788132195880165638775046382833) (2869459442519108977641515838410733399405463746618268946460846889861666362928351669307893438957894880622806011017830645994804822378523554013342901207040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G031082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (2869459442519108977641515838410733399405463746618268946460846889861666362928351669307893438957894880622806011017830645994804822378523554013342901207040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (140110324341753368048902140547399091767844909502845163401408539544026677877360921352924484324115960967910449756730012011465079217701345410807758848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-911001999636214443759213857223136894591312501880490789975419774469890799799518023510878912978334303504296693340439198904246423924788132195880165638775046382833 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 2869459442519108977641515838410733399405463746618268946460846889861666362928351669307893438957894880622806011017830645994804822378523554013342901207040000000000) * (140110324341753368048902140547399091767844909502845163401408539544026677877360921352924484324115960967910449756730012011465079217701345410807758848000000000000000000000 : Int) = (538219938195467900021267259922802883635243088606814794872718671577737602075442399304994911268605892160301122743930399905561390274494858409144253150148340052624309251571 : Int) * 2869459442519108977641515838410733399405463746618268946460846889861666362928351669307893438957894880622806011017830645994804822378523554013342901207040000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082F04LogY) * q11EdgeS003G031082F04LogP6) / ((1 : Rat) - (q11EdgeS003G031082F04LogY ^ 2))))) + ((q11EdgeS003G031082F04LogK : Rat) * L2.lo)) = N3.frac (538219938195467900021267259922802883635243088606814794872718671577737602075442399304994911268605892160301122743930399905561390274494858409144253150148340052624309251571) (140110324341753368048902140547399091767844909502845163401408539544026677877360921352924484324115960967910449756730012011465079217701345410807758848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8151192860916935514841646867195353068745230652840688525358973482858921811662469120839391414290471235393527917577829238944929408544921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2049613887513649269743939884579095285289616961870192104614890635615475973520251192362781027827067771873432865012736175710574873127516824295244929433600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4782432404198514962735859730684555665675772911030448244101411483102777271547252782179822398263158134371343351696384409991341370630872590022238168678400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2587857797860273281815822864890260533426008190902804319718991110975274199309727146621979168894549426206021048446203568233548079395490872 : Int) * 2049613887513649269743939884579095285289616961870192104614890635615475973520251192362781027827067771873432865012736175710574873127516824295244929433600000000000 + (153254964191201817907109938260769000541407133729054892753333954547429935247430143118039798505837378757469307548350072849493518254761134660802754288227 : Int) * 8151192860916935514841646867195353068745230652840688525358973482858921811662469120839391414290471235393527917577829238944929408544921875) * (4782432404198514962735859730684555665675772911030448244101411483102777271547252782179822398263158134371343351696384409991341370630872590022238168678400000000000 : Int) = (-1518336665345167573373081278472048445768598833940918025890110124600926211777857008030124187079704779479920054699208562948110366577010468470914980980878890626329 : Int) * 8151192860916935514841646867195353068745230652840688525358973482858921811662469120839391414290471235393527917577829238944929408544921875 * 2049613887513649269743939884579095285289616961870192104614890635615475973520251192362781027827067771873432865012736175710574873127516824295244929433600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F04LogY) * q11EdgeS003G031082F04LogP6) / ((1 : Rat) - (q11EdgeS003G031082F04LogY ^ 2))))) = N3.frac (-1518336665345167573373081278472048445768598833940918025890110124600926211777857008030124187079704779479920054699208562948110366577010468470914980980878890626329) (4782432404198514962735859730684555665675772911030448244101411483102777271547252782179822398263158134371343351696384409991341370630872590022238168678400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4782432404198514962735859730684555665675772911030448244101411483102777271547252782179822398263158134371343351696384409991341370630872590022238168678400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (800422160429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (4782432404198514962735859730684555665675772911030448244101411483102777271547252782179822398263158134371343351696384409991341370630872590022238168678400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1518336665345167573373081278472048445768598833940918025890110124600926211777857008030124187079704779479920054699208562948110366577010468470914980980878890626329 : Int) * 800422160429 + (1 : Int) * 4782432404198514962735859730684555665675772911030448244101411483102777271547252782179822398263158134371343351696384409991341370630872590022238168678400000000000) * (4782432404198514962735859730684555665675772911030448244101411483102777271547252782179822398263158134371343351696384409991341370630872590022238168678400000000000 : Int) = (-1518336665339192685819199351712149003266047811575318622300149166868311511785279252593253978863877142881661578155132800585049500850556530746374554331278890626329 : Int) * 4782432404198514962735859730684555665675772911030448244101411483102777271547252782179822398263158134371343351696384409991341370630872590022238168678400000000000 * 800422160429 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F04LogY) * q11EdgeS003G031082F04LogP6) / ((1 : Rat) - (q11EdgeS003G031082F04LogY ^ 2))))) + ((q11EdgeS003G031082F04LogUp - q11EdgeS003G031082F04LogDown) / q11EdgeS003G031082F04LogDown)) = N3.frac (-1518336665339192685819199351712149003266047811575318622300149166868311511785279252593253978863877142881661578155132800585049500850556530746374554331278890626329) (4782432404198514962735859730684555665675772911030448244101411483102777271547252782179822398263158134371343351696384409991341370630872590022238168678400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G031082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (4782432404198514962735859730684555665675772911030448244101411483102777271547252782179822398263158134371343351696384409991341370630872590022238168678400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46703441447251122682967380182466363922614969834281721133802846514675559292453640450974828108038653655970149918910004003821693072567115136935919616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1518336665339192685819199351712149003266047811575318622300149166868311511785279252593253978863877142881661578155132800585049500850556530746374554331278890626329 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 4782432404198514962735859730684555665675772911030448244101411483102777271547252782179822398263158134371343351696384409991341370630872590022238168678400000000000) * (46703441447251122682967380182466363922614969834281721133802846514675559292453640450974828108038653655970149918910004003821693072567115136935919616000000000000000000000 : Int) = (179406646072198590897142976661295006564897645908745622004964867362315748647659112810227739365537545560451075860625024054408379432002211878959937605620391562644230320303 : Int) * 4782432404198514962735859730684555665675772911030448244101411483102777271547252782179822398263158134371343351696384409991341370630872590022238168678400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F04LogY) * q11EdgeS003G031082F04LogP6) / ((1 : Rat) - (q11EdgeS003G031082F04LogY ^ 2))))) + ((q11EdgeS003G031082F04LogUp - q11EdgeS003G031082F04LogDown) / q11EdgeS003G031082F04LogDown)) + ((q11EdgeS003G031082F04LogK : Rat) * L2.hi)) = N3.frac (179406646072198590897142976661295006564897645908745622004964867362315748647659112810227739365537545560451075860625024054408379432002211878959937605620391562644230320303) (46703441447251122682967380182466363922614969834281721133802846514675559292453640450974828108038653655970149918910004003821693072567115136935919616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (140110324341753368048902140547399091767844909502845163401408539544026677877360921352924484324115960967910449756730012011465079217701345410807758848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4223665052001 : Int) * 140110324341753368048902140547399091767844909502845163401408539544026677877360921352924484324115960967910449756730012011465079217701345410807758848000000000000000000000 ≤ (538219938195467900021267259922802883635243088606814794872718671577737602075442399304994911268605892160301122743930399905561390274494858409144253150148340052624309251571 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8311462556838609965691149237999880495079021800904111079713735557736228416862620098200035513828530428925642092432473579319761353824102163229252277331765782446495236096 rfl
  have hInt115 : (538219938195467900021267259922802883635243088606814794872718671577737602075442399304994911268605892160301122743930399905561390274494858409144253150148340052624309251571 : Int) * 1099511627776 < ((4223665052001 : Int)+1) * 140110324341753368048902140547399091767844909502845163401408539544026677877360921352924484324115960967910449756730012011465079217701345410807758848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131798861784914758083210991309399211272765887701941052321694803986290449460498301254724448810287430538984807664297538432145317863877243247578506570668234217553504763903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082F04LogY) * q11EdgeS003G031082F04LogP6) / ((1 : Rat) - (q11EdgeS003G031082F04LogY ^ 2))))) + ((q11EdgeS003G031082F04LogK : Rat) * L2.lo))) = N3.frac (4223665052001) 1099511627776 := root129_rdn_cert (4223665052001 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46703441447251122682967380182466363922614969834281721133802846514675559292453640450974828108038653655970149918910004003821693072567115136935919616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4223665052167 : Int)-1) * 46703441447251122682967380182466363922614969834281721133802846514675559292453640450974828108038653655970149918910004003821693072567115136935919616000000000000000000000 < (179406646072198590897142976661295006564897645908745622004964867362315748647659112810227739365537545560451075860625024054408379432002211878959937605620391562644230320303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40149872393684758613300908559319883711343537248861676865286932941310472430310364578897018627754753734417572160892323228365111485105324335249965125453954251005391536127 rfl
  have hInt119 : (179406646072198590897142976661295006564897645908745622004964867362315748647659112810227739365537545560451075860625024054408379432002211878959937605620391562644230320303 : Int) * 1099511627776 ≤ (4223665052167 : Int) * 46703441447251122682967380182466363922614969834281721133802846514675559292453640450974828108038653655970149918910004003821693072567115136935919616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6553569053566364069666471623146480211271432585420044268515913573365086862143275872077809480283899921552577758017680775456581587461790801685954490546045748994608463872 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F04LogY) * q11EdgeS003G031082F04LogP6) / ((1 : Rat) - (q11EdgeS003G031082F04LogY ^ 2))))) + ((q11EdgeS003G031082F04LogUp - q11EdgeS003G031082F04LogDown) / q11EdgeS003G031082F04LogDown)) + ((q11EdgeS003G031082F04LogK : Rat) * L2.hi))) = N3.frac (4223665052167) 1099511627776 := root129_rup_cert (4223665052167 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G031082F04LogPositive.lo = N3.frac (4223665052001) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G031082F04LogPositive.hi = N3.frac (4223665052167) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4223665052001 : Int) * 1099511627776 = (4223665052001 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G031082F04LogY) * q11EdgeS003G031082F04LogP6) / ((1 : Rat) - (q11EdgeS003G031082F04LogY ^ 2))))) + ((q11EdgeS003G031082F04LogK : Rat) * L2.lo))) = q11EdgeS003G031082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4223665052167 : Int) * 1099511627776 = (4223665052167 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G031082F04LogY * q11EdgeS003G031082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G031082F04LogY) * q11EdgeS003G031082F04LogP6) / ((1 : Rat) - (q11EdgeS003G031082F04LogY ^ 2))))) + ((q11EdgeS003G031082F04LogUp - q11EdgeS003G031082F04LogDown) / q11EdgeS003G031082F04LogDown)) + ((q11EdgeS003G031082F04LogK : Rat) * L2.hi))) = q11EdgeS003G031082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G031082F04LogValue : QI := ⟨((4223665052001 : Rat) / 1099511627776), ((4223665052167 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G031082F04LogValue_exact : logI q11EdgeS003G031082F04LogArgument = q11EdgeS003G031082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G031082F04LogArgument q11EdgeS003G031082F04LogK q11EdgeS003G031082F04LogPositive q11EdgeS003G031082F04LogValue q11EdgeS003G031082F04LogK_exact q11EdgeS003G031082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F04LogArgument = N3.frac (78482330963324730083199331543000632425608841) (1684506309122428803295376766640746025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1684506309122428803295376766640746025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1684506309122428803295376766640746024999999 rfl
  have hInt7 : (0 : Int) * 1684506309122428803295376766640746025000000 < (78482330963324730083199331543000632425608841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 78482330963324730083199331543000632425608840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G031082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082F04LogPositive.lo = N3.frac (4223665052001) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G031082F04LogPositive.hi = N3.frac (4223665052167) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G031082F04LogValue.lo = N3.frac (4223665052001) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G031082F04LogValue.hi = N3.frac (4223665052167) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4223665052001 : Int) * 1099511627776 = (4223665052001 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G031082F04LogPositive.lo = q11EdgeS003G031082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4223665052167 : Int) * 1099511627776 = (4223665052167 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G031082F04LogPositive.hi = q11EdgeS003G031082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G031082F04AtanMagnitude : Rat := ((8841291573735113180221 : Rat) / 560262680825000000000)
def q11EdgeS003G031082F04AtanReduced : Rat := ((560262680825000000000 : Rat) / 8841291573735113180221)
def q11EdgeS003G031082F04AtanRatio : Rat := ((560262680825000000000 : Rat) / 8841291573735113180221)
def q11EdgeS003G031082F04AtanDown : Rat := ((69674812445 : Rat) / 1099511627776)
def q11EdgeS003G031082F04AtanUp : Rat := ((34837406223 : Rat) / 549755813888)
def q11EdgeS003G031082F04AtanIndex : Nat := 0
theorem q11EdgeS003G031082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G031082F04AtanArgument = q11EdgeS003G031082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G031082F04AtanArgument = N3.frac (8841291573735113180221) (560262680825000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (0 : Int) * 560262680825000000000 ≤ (8841291573735113180221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8841291573735113180221 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G031082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G031082F04AtanMagnitude = N3.frac (8841291573735113180221) (560262680825000000000) := rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8841291573735113180221 : Int) * 560262680825000000000 = (8841291573735113180221 : Int) * 560262680825000000000 := rfl
  have hBridge11 : q11EdgeS003G031082F04AtanArgument = q11EdgeS003G031082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G031082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G031082F04AtanMagnitude = q11EdgeS003G031082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G031082F04AtanMagnitude = N3.frac (8841291573735113180221) (560262680825000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt5 : (1 : Int) * 560262680825000000000 < (8841291573735113180221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8281028892910113180220 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G031082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (560262680825000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8841291573735113180221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8841291573735113180221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 560262680825000000000 * (8841291573735113180221 : Int) = (560262680825000000000 : Int) * 1 * (8841291573735113180221 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G031082F04AtanMagnitude) = N3.frac (560262680825000000000) (8841291573735113180221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G031082F04AtanReduced = N3.frac (560262680825000000000) (8841291573735113180221) := rfl
  have hInt14 : (8841291573735113180221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8841291573735113180221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (560262680825000000000 : Int) * 8841291573735113180221 = (560262680825000000000 : Int) * 8841291573735113180221 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G031082F04AtanMagnitude) = q11EdgeS003G031082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G031082F04AtanIndex_exact : atIdx q11EdgeS003G031082F04AtanReduced = q11EdgeS003G031082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G031082F04AtanReduced = N3.frac (560262680825000000000) (8841291573735113180221) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8841291573735113180221 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8841291573735113180220 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (560262680825000000000 : Int) * 8 < (1 : Int) * 8841291573735113180221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4359190127135113180220 rfl
  have hBridge13 : q11EdgeS003G031082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G031082F04AtanIndex]
theorem q11EdgeS003G031082F04AtanRatio_exact : (q11EdgeS003G031082F04AtanReduced - (q11EdgeS003G031082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G031082F04AtanReduced * ((q11EdgeS003G031082F04AtanIndex : Rat) / 4)) = q11EdgeS003G031082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G031082F04AtanReduced = N3.frac (560262680825000000000) (8841291573735113180221) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G031082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G031082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G031082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G031082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8841291573735113180221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8841291573735113180221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((560262680825000000000 : Int) * 1 - (0 : Int) * 8841291573735113180221) * (8841291573735113180221 : Int) = (560262680825000000000 : Int) * 8841291573735113180221 * 1 := rfl
  have hBridge16 : (q11EdgeS003G031082F04AtanReduced - ((q11EdgeS003G031082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (560262680825000000000) (8841291573735113180221) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8841291573735113180221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (560262680825000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8841291573735113180221 * 1 := rfl
  have hBridge22 : (q11EdgeS003G031082F04AtanReduced * ((q11EdgeS003G031082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G031082F04AtanReduced * ((q11EdgeS003G031082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8841291573735113180221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8841291573735113180221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (560262680825000000000 : Int) * 1 * (8841291573735113180221 : Int) = (560262680825000000000 : Int) * 8841291573735113180221 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082F04AtanReduced - ((q11EdgeS003G031082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082F04AtanReduced * ((q11EdgeS003G031082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (560262680825000000000) (8841291573735113180221) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G031082F04AtanRatio = N3.frac (560262680825000000000) (8841291573735113180221) := rfl
  have hInt35 : (8841291573735113180221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8841291573735113180221 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (560262680825000000000 : Int) * 8841291573735113180221 = (560262680825000000000 : Int) * 8841291573735113180221 := rfl
  have hBridge38 : ((q11EdgeS003G031082F04AtanReduced - ((q11EdgeS003G031082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G031082F04AtanReduced * ((q11EdgeS003G031082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G031082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G031082F04AtanDown_exact : rdn q11EdgeS003G031082F04AtanRatio = q11EdgeS003G031082F04AtanDown := by
  have hBridge1 : q11EdgeS003G031082F04AtanRatio = N3.frac (560262680825000000000) (8841291573735113180221) := rfl
  have hInt2 : 0 < (8841291573735113180221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (69674812445 : Int) * 8841291573735113180221 ≤ (560262680825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4488393652454341349655 rfl
  have hInt4 : (560262680825000000000 : Int) * 1099511627776 < ((69674812445 : Int)+1) * 8841291573735113180221 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4352897921280771830565 rfl
  have hBridge5 : (rdn q11EdgeS003G031082F04AtanRatio) = N3.frac (69674812445) 1099511627776 := root129_rdn_cert (69674812445 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69674812445 : Int) * 1099511627776 = (69674812445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G031082F04AtanRatio) = q11EdgeS003G031082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G031082F04AtanUp_exact : rup q11EdgeS003G031082F04AtanRatio = q11EdgeS003G031082F04AtanUp := by
  have hBridge1 : q11EdgeS003G031082F04AtanRatio = N3.frac (560262680825000000000) (8841291573735113180221) := rfl
  have hInt2 : 0 < (8841291573735113180221 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((69674812446 : Int)-1) * 8841291573735113180221 < (560262680825000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4488393652454341349654 rfl
  have hInt4 : (560262680825000000000 : Int) * 1099511627776 ≤ (69674812446 : Int) * 8841291573735113180221 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4352897921280771830566 rfl
  have hBridge5 : (rup q11EdgeS003G031082F04AtanRatio) = N3.frac (69674812446) 1099511627776 := root129_rup_cert (69674812446 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G031082F04AtanUp = N3.frac (34837406223) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (69674812446 : Int) * 549755813888 = (34837406223 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G031082F04AtanRatio) = q11EdgeS003G031082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G031082F04AtanH0 : Rat := ((255301372506814601118102426582033371649886741118130020552656205942487755692484180854567657509735708129038151782144106152399 : Rat) / (99 * 2 ^ 400))
def q11EdgeS003G031082F04AtanH1 : Rat := ((70318227262640691253210578410115699816863818547746481124112658140538332550560224218471737870259113 : Rat) / (99 * 2 ^ 320))
def q11EdgeS003G031082F04AtanH2 : Rat := ((174417705101421880835086202098730017429787433873335833732545351075285820699 : Rat) / (495 * 2 ^ 240))
def q11EdgeS003G031082F04AtanH3 : Rat := ((144238247173536568556363489394548471424352483449199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G031082F04AtanH4 : Rat := ((13254492800357707579865711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G031082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G031082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G031082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G031082F04AtanP1 : Rat := ((4854579489245926878025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G031082F04AtanP2 : Rat := ((23566942017407244276768419687785123227900625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G031082F04AtanP3 : Rat := ((114407593341953233500949768209269649551233787237758136281196265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G031082F04AtanP4 : Rat := ((555400756051835032803878741738467117749690677947731382315841074342197846742444875390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G031082F04AtanP5 : Rat := ((2696237118640918945049904313976472033195002680576862874509230692269610323890877004750735872351101558603515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G031082F04AtanP6 : Rat := ((13089097414297741843753266291215996656691800290855828373823866452637903594577672950022470376129791399361239759393089801445556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G031082F04AtanH6_exact : hsum (-q11EdgeS003G031082F04AtanDown ^ 2) 6 0 = q11EdgeS003G031082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69674812445 : Int) * (69674812445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4854579489245926878025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04AtanDown ^ 2) = (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) := pow_two q11EdgeS003G031082F04AtanDown
  have hBridge8 : (q11EdgeS003G031082F04AtanDown ^ 2) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F04AtanDown ^ 2)) = N3.frac (-4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G031082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G031082F04AtanH5_exact : hsum (-q11EdgeS003G031082F04AtanDown ^ 2) 5 1 = q11EdgeS003G031082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69674812445 : Int) * (69674812445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4854579489245926878025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04AtanDown ^ 2) = (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) := pow_two q11EdgeS003G031082F04AtanDown
  have hBridge8 : (q11EdgeS003G031082F04AtanDown ^ 2) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F04AtanDown ^ 2)) = N3.frac (-4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4854579489245926878025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH6)) = q11EdgeS003G031082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F04AtanDown ^ 2) 5 0 q11EdgeS003G031082F04AtanH6 q11EdgeS003G031082F04AtanH5 q11EdgeS003G031082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_6a6a4ef51c1500b8 : q11EdgeS003G031082F04AtanH4 = N3.frac (13254492800357707579865711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F04AtanH4_exact : hsum (-q11EdgeS003G031082F04AtanDown ^ 2) 4 2 = q11EdgeS003G031082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69674812445 : Int) * (69674812445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4854579489245926878025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04AtanDown ^ 2) = (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) := pow_two q11EdgeS003G031082F04AtanDown
  have hBridge8 : (q11EdgeS003G031082F04AtanDown ^ 2) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F04AtanDown ^ 2)) = N3.frac (-4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F04AtanH4 = N3.frac (13254492800357707579865711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a6a4ef51c1500b8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4854579489245926878025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4854579489245926878025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH5) = N3.frac (-4854579489245926878025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4854579489245926878025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13254492800357707579865711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH5)) = N3.frac (13254492800357707579865711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13254492800357707579865711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13254492800357707579865711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH5)) = q11EdgeS003G031082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F04AtanDown ^ 2) 4 1 q11EdgeS003G031082F04AtanH5 q11EdgeS003G031082F04AtanH4 q11EdgeS003G031082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_7051865ad479a266 : q11EdgeS003G031082F04AtanH3 = N3.frac (144238247173536568556363489394548471424352483449199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F04AtanH3_exact : hsum (-q11EdgeS003G031082F04AtanDown ^ 2) 3 3 = q11EdgeS003G031082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69674812445 : Int) * (69674812445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4854579489245926878025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04AtanDown ^ 2) = (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) := pow_two q11EdgeS003G031082F04AtanDown
  have hBridge8 : (q11EdgeS003G031082F04AtanDown ^ 2) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F04AtanDown ^ 2)) = N3.frac (-4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F04AtanH3 = N3.frac (144238247173536568556363489394548471424352483449199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7051865ad479a266
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F04AtanH4 = N3.frac (13254492800357707579865711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_6a6a4ef51c1500b8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4854579489245926878025 : Int) * (13254492800357707579865711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-64344988888974335114472720623363931654976900775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH4) = N3.frac (-64344988888974335114472720623363931654976900775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-64344988888974335114472720623363931654976900775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144238247173536568556363489394548471424352483449199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH4)) = N3.frac (144238247173536568556363489394548471424352483449199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144238247173536568556363489394548471424352483449199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144238247173536568556363489394548471424352483449199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH4)) = q11EdgeS003G031082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F04AtanDown ^ 2) 3 2 q11EdgeS003G031082F04AtanH4 q11EdgeS003G031082F04AtanH3 q11EdgeS003G031082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6eadec2ac87ff5ff : q11EdgeS003G031082F04AtanH2 = N3.frac (174417705101421880835086202098730017429787433873335833732545351075285820699) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F04AtanH2_exact : hsum (-q11EdgeS003G031082F04AtanDown ^ 2) 2 4 = q11EdgeS003G031082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69674812445 : Int) * (69674812445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4854579489245926878025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04AtanDown ^ 2) = (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) := pow_two q11EdgeS003G031082F04AtanDown
  have hBridge8 : (q11EdgeS003G031082F04AtanDown ^ 2) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F04AtanDown ^ 2)) = N3.frac (-4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F04AtanH2 = N3.frac (174417705101421880835086202098730017429787433873335833732545351075285820699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6eadec2ac87ff5ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F04AtanH3 = N3.frac (144238247173536568556363489394548471424352483449199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7051865ad479a266
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4854579489245926878025 : Int) * (144238247173536568556363489394548471424352483449199 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-100030862327633558732050094963783127426694383470088624298732570536707425 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH3) = N3.frac (-100030862327633558732050094963783127426694383470088624298732570536707425) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-100030862327633558732050094963783127426694383470088624298732570536707425 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (174417705101421880835086202098730017429787433873335833732545351075285820699 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH3)) = N3.frac (174417705101421880835086202098730017429787433873335833732545351075285820699) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (174417705101421880835086202098730017429787433873335833732545351075285820699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (174417705101421880835086202098730017429787433873335833732545351075285820699 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH3)) = q11EdgeS003G031082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F04AtanDown ^ 2) 2 3 q11EdgeS003G031082F04AtanH3 q11EdgeS003G031082F04AtanH2 q11EdgeS003G031082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_9e09c73e0798616c : q11EdgeS003G031082F04AtanH1 = N3.frac (70318227262640691253210578410115699816863818547746481124112658140538332550560224218471737870259113) (((99 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F04AtanH1_exact : hsum (-q11EdgeS003G031082F04AtanDown ^ 2) 1 5 = q11EdgeS003G031082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69674812445 : Int) * (69674812445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4854579489245926878025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04AtanDown ^ 2) = (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) := pow_two q11EdgeS003G031082F04AtanDown
  have hBridge8 : (q11EdgeS003G031082F04AtanDown ^ 2) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F04AtanDown ^ 2)) = N3.frac (-4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F04AtanH1 = N3.frac (70318227262640691253210578410115699816863818547746481124112658140538332550560224218471737870259113) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e09c73e0798616c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F04AtanH2 = N3.frac (174417705101421880835086202098730017429787433873335833732545351075285820699) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6eadec2ac87ff5ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4854579489245926878025 : Int) * (174417705101421880835086202098730017429787433873335833732545351075285820699 : Int) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (-169344922749341465825137893479519965025430690023060284139714917594918400200913932286010998647895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH2) = N3.frac (-169344922749341465825137893479519965025430690023060284139714917594918400200913932286010998647895) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 320 : Nat) : Int) + (-169344922749341465825137893479519965025430690023060284139714917594918400200913932286010998647895 : Int) * 3) * (((99 * 2 ^ 320 : Nat) : Int) : Int) = (70318227262640691253210578410115699816863818547746481124112658140538332550560224218471737870259113 : Int) * 3 * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH2)) = N3.frac (70318227262640691253210578410115699816863818547746481124112658140538332550560224218471737870259113) (((99 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (70318227262640691253210578410115699816863818547746481124112658140538332550560224218471737870259113 : Int) * ((99 * 2 ^ 320 : Nat) : Int) = (70318227262640691253210578410115699816863818547746481124112658140538332550560224218471737870259113 : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH2)) = q11EdgeS003G031082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F04AtanDown ^ 2) 1 4 q11EdgeS003G031082F04AtanH2 q11EdgeS003G031082F04AtanH1 q11EdgeS003G031082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_67594f2e44d2f257 : q11EdgeS003G031082F04AtanH0 = N3.frac (255301372506814601118102426582033371649886741118130020552656205942487755692484180854567657509735708129038151782144106152399) (((99 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F04AtanH0_exact : hsum (-q11EdgeS003G031082F04AtanDown ^ 2) 0 6 = q11EdgeS003G031082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (69674812445 : Int) * (69674812445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4854579489245926878025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G031082F04AtanDown ^ 2) = (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) := pow_two q11EdgeS003G031082F04AtanDown
  have hBridge8 : (q11EdgeS003G031082F04AtanDown ^ 2) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G031082F04AtanDown ^ 2)) = N3.frac (-4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G031082F04AtanH0 = N3.frac (255301372506814601118102426582033371649886741118130020552656205942487755692484180854567657509735708129038151782144106152399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_67594f2e44d2f257
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G031082F04AtanH1 = N3.frac (70318227262640691253210578410115699816863818547746481124112658140538332550560224218471737870259113) (((99 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_9e09c73e0798616c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4854579489245926878025 : Int) * (70318227262640691253210578410115699816863818547746481124112658140538332550560224218471737870259113 : Int) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (-341365423789349257833571446264803908754132371963107217579070355036358887183097413767232464997937183116262243157895691825 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH1) = N3.frac (-341365423789349257833571446264803908754132371963107217579070355036358887183097413767232464997937183116262243157895691825) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 400 : Nat) : Int) + (-341365423789349257833571446264803908754132371963107217579070355036358887183097413767232464997937183116262243157895691825 : Int) * 1) * (((99 * 2 ^ 400 : Nat) : Int) : Int) = (255301372506814601118102426582033371649886741118130020552656205942487755692484180854567657509735708129038151782144106152399 : Int) * 1 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH1)) = N3.frac (255301372506814601118102426582033371649886741118130020552656205942487755692484180854567657509735708129038151782144106152399) (((99 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (255301372506814601118102426582033371649886741118130020552656205942487755692484180854567657509735708129038151782144106152399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) = (255301372506814601118102426582033371649886741118130020552656205942487755692484180854567657509735708129038151782144106152399 : Int) * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G031082F04AtanDown ^ 2)) * q11EdgeS003G031082F04AtanH1)) = q11EdgeS003G031082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G031082F04AtanDown ^ 2) 0 5 q11EdgeS003G031082F04AtanH1 q11EdgeS003G031082F04AtanH0 q11EdgeS003G031082F04AtanH1_exact hBridge33
theorem q11EdgeS003G031082F04AtanP0_exact : (q11EdgeS003G031082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G031082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G031082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G031082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_05454cc22340faf8 : q11EdgeS003G031082F04AtanP1 = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F04AtanP1_exact : (q11EdgeS003G031082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G031082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G031082F04AtanP1 = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05454cc22340faf8
  have hBridge2 : q11EdgeS003G031082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69674812445 : Int) * (69674812445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4854579489245926878025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F04AtanDown ^ 2) = (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) := pow_two q11EdgeS003G031082F04AtanDown
  have hBridge10 : (q11EdgeS003G031082F04AtanDown ^ 2) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4854579489245926878025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4854579489245926878025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F04AtanP0 * (q11EdgeS003G031082F04AtanDown ^ 2)) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4854579489245926878025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4854579489245926878025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F04AtanP0 * (q11EdgeS003G031082F04AtanDown ^ 2)) = q11EdgeS003G031082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F04AtanDown ^ 2) 0 q11EdgeS003G031082F04AtanP0 q11EdgeS003G031082F04AtanP1 q11EdgeS003G031082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_57280715a196597a : q11EdgeS003G031082F04AtanP2 = N3.frac (23566942017407244276768419687785123227900625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F04AtanP2_exact : (q11EdgeS003G031082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G031082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G031082F04AtanP2 = N3.frac (23566942017407244276768419687785123227900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_57280715a196597a
  have hBridge2 : q11EdgeS003G031082F04AtanP1 = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_05454cc22340faf8
  have hBridge3 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69674812445 : Int) * (69674812445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4854579489245926878025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F04AtanDown ^ 2) = (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) := pow_two q11EdgeS003G031082F04AtanDown
  have hBridge10 : (q11EdgeS003G031082F04AtanDown ^ 2) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4854579489245926878025 : Int) * (4854579489245926878025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (23566942017407244276768419687785123227900625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F04AtanP1 * (q11EdgeS003G031082F04AtanDown ^ 2)) = N3.frac (23566942017407244276768419687785123227900625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23566942017407244276768419687785123227900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (23566942017407244276768419687785123227900625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F04AtanP1 * (q11EdgeS003G031082F04AtanDown ^ 2)) = q11EdgeS003G031082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F04AtanDown ^ 2) 1 q11EdgeS003G031082F04AtanP1 q11EdgeS003G031082F04AtanP2 q11EdgeS003G031082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a8436de20b4b319e : q11EdgeS003G031082F04AtanP3 = N3.frac (114407593341953233500949768209269649551233787237758136281196265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F04AtanP3_exact : (q11EdgeS003G031082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G031082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G031082F04AtanP3 = N3.frac (114407593341953233500949768209269649551233787237758136281196265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a8436de20b4b319e
  have hBridge2 : q11EdgeS003G031082F04AtanP2 = N3.frac (23566942017407244276768419687785123227900625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_57280715a196597a
  have hBridge3 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69674812445 : Int) * (69674812445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4854579489245926878025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F04AtanDown ^ 2) = (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) := pow_two q11EdgeS003G031082F04AtanDown
  have hBridge10 : (q11EdgeS003G031082F04AtanDown ^ 2) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23566942017407244276768419687785123227900625 : Int) * (4854579489245926878025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (114407593341953233500949768209269649551233787237758136281196265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F04AtanP2 * (q11EdgeS003G031082F04AtanDown ^ 2)) = N3.frac (114407593341953233500949768209269649551233787237758136281196265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (114407593341953233500949768209269649551233787237758136281196265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (114407593341953233500949768209269649551233787237758136281196265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F04AtanP2 * (q11EdgeS003G031082F04AtanDown ^ 2)) = q11EdgeS003G031082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F04AtanDown ^ 2) 2 q11EdgeS003G031082F04AtanP2 q11EdgeS003G031082F04AtanP3 q11EdgeS003G031082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d84a2a13739171af : q11EdgeS003G031082F04AtanP4 = N3.frac (555400756051835032803878741738467117749690677947731382315841074342197846742444875390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F04AtanP4_exact : (q11EdgeS003G031082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G031082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G031082F04AtanP4 = N3.frac (555400756051835032803878741738467117749690677947731382315841074342197846742444875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d84a2a13739171af
  have hBridge2 : q11EdgeS003G031082F04AtanP3 = N3.frac (114407593341953233500949768209269649551233787237758136281196265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a8436de20b4b319e
  have hBridge3 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69674812445 : Int) * (69674812445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4854579489245926878025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F04AtanDown ^ 2) = (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) := pow_two q11EdgeS003G031082F04AtanDown
  have hBridge10 : (q11EdgeS003G031082F04AtanDown ^ 2) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (114407593341953233500949768209269649551233787237758136281196265625 : Int) * (4854579489245926878025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (555400756051835032803878741738467117749690677947731382315841074342197846742444875390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F04AtanP3 * (q11EdgeS003G031082F04AtanDown ^ 2)) = N3.frac (555400756051835032803878741738467117749690677947731382315841074342197846742444875390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (555400756051835032803878741738467117749690677947731382315841074342197846742444875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (555400756051835032803878741738467117749690677947731382315841074342197846742444875390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F04AtanP3 * (q11EdgeS003G031082F04AtanDown ^ 2)) = q11EdgeS003G031082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F04AtanDown ^ 2) 3 q11EdgeS003G031082F04AtanP3 q11EdgeS003G031082F04AtanP4 q11EdgeS003G031082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_99096b51e7546ecd : q11EdgeS003G031082F04AtanP5 = N3.frac (2696237118640918945049904313976472033195002680576862874509230692269610323890877004750735872351101558603515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F04AtanP5_exact : (q11EdgeS003G031082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G031082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G031082F04AtanP5 = N3.frac (2696237118640918945049904313976472033195002680576862874509230692269610323890877004750735872351101558603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99096b51e7546ecd
  have hBridge2 : q11EdgeS003G031082F04AtanP4 = N3.frac (555400756051835032803878741738467117749690677947731382315841074342197846742444875390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d84a2a13739171af
  have hBridge3 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69674812445 : Int) * (69674812445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4854579489245926878025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F04AtanDown ^ 2) = (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) := pow_two q11EdgeS003G031082F04AtanDown
  have hBridge10 : (q11EdgeS003G031082F04AtanDown ^ 2) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (555400756051835032803878741738467117749690677947731382315841074342197846742444875390625 : Int) * (4854579489245926878025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2696237118640918945049904313976472033195002680576862874509230692269610323890877004750735872351101558603515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F04AtanP4 * (q11EdgeS003G031082F04AtanDown ^ 2)) = N3.frac (2696237118640918945049904313976472033195002680576862874509230692269610323890877004750735872351101558603515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2696237118640918945049904313976472033195002680576862874509230692269610323890877004750735872351101558603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2696237118640918945049904313976472033195002680576862874509230692269610323890877004750735872351101558603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F04AtanP4 * (q11EdgeS003G031082F04AtanDown ^ 2)) = q11EdgeS003G031082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F04AtanDown ^ 2) 4 q11EdgeS003G031082F04AtanP4 q11EdgeS003G031082F04AtanP5 q11EdgeS003G031082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_81412b2e6a310189 : q11EdgeS003G031082F04AtanP6 = N3.frac (13089097414297741843753266291215996656691800290855828373823866452637903594577672950022470376129791399361239759393089801445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F04AtanP6_exact : (q11EdgeS003G031082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G031082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G031082F04AtanP6 = N3.frac (13089097414297741843753266291215996656691800290855828373823866452637903594577672950022470376129791399361239759393089801445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_81412b2e6a310189
  have hBridge2 : q11EdgeS003G031082F04AtanP5 = N3.frac (2696237118640918945049904313976472033195002680576862874509230692269610323890877004750735872351101558603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_99096b51e7546ecd
  have hBridge3 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (69674812445 : Int) * (69674812445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4854579489245926878025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G031082F04AtanDown ^ 2) = (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanDown) := pow_two q11EdgeS003G031082F04AtanDown
  have hBridge10 : (q11EdgeS003G031082F04AtanDown ^ 2) = N3.frac (4854579489245926878025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2696237118640918945049904313976472033195002680576862874509230692269610323890877004750735872351101558603515625 : Int) * (4854579489245926878025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13089097414297741843753266291215996656691800290855828373823866452637903594577672950022470376129791399361239759393089801445556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G031082F04AtanP5 * (q11EdgeS003G031082F04AtanDown ^ 2)) = N3.frac (13089097414297741843753266291215996656691800290855828373823866452637903594577672950022470376129791399361239759393089801445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13089097414297741843753266291215996656691800290855828373823866452637903594577672950022470376129791399361239759393089801445556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13089097414297741843753266291215996656691800290855828373823866452637903594577672950022470376129791399361239759393089801445556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G031082F04AtanP5 * (q11EdgeS003G031082F04AtanDown ^ 2)) = q11EdgeS003G031082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G031082F04AtanDown ^ 2) 5 q11EdgeS003G031082F04AtanP5 q11EdgeS003G031082F04AtanP6 q11EdgeS003G031082F04AtanP5_exact hBridge19
def q11EdgeS003G031082F04AtanSeries : QI := ⟨((279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465 : Rat) / (1287 * 2 ^ 520)), ((279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS003G031082F04AtanShifted : QI := ⟨((279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465 : Rat) / (1287 * 2 ^ 520)), ((279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727 : Rat) / (1287 * 2 ^ 520))⟩
def q11EdgeS003G031082F04AtanPositive : QI := ⟨((635092782849690534889864781822333097526345063347222590984022440672210523411841845823030981858341344663373402868923106598450302085913054739697451406808363753799829297557687401 : Rat) / (122737884521484375 * 2 ^ 520)), ((635092782850073708925744378222415111018842332289709907130713346628008895247229892560504030705867111438572576253422792966415081253744418633988427857295931104829125880354419607 : Rat) / (122737884521484375 * 2 ^ 520))⟩
def q11EdgeS003G031082F04AtanValue : QI := ⟨((207190881507 : Rat) / 137438953472), ((828763526029 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_ece819a048dd2c3e : q11EdgeS003G031082F04AtanSeries.lo = N3.frac (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a03d91bc7482f9e : q11EdgeS003G031082F04AtanSeries.hi = N3.frac (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F04AtanSeries_exact : atser q11EdgeS003G031082F04AtanRatio = q11EdgeS003G031082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G031082F04AtanRatio q11EdgeS003G031082F04AtanDown q11EdgeS003G031082F04AtanUp q11EdgeS003G031082F04AtanH0 q11EdgeS003G031082F04AtanP6 q11EdgeS003G031082F04AtanSeries
    q11EdgeS003G031082F04AtanDown_exact q11EdgeS003G031082F04AtanUp_exact q11EdgeS003G031082F04AtanH0_exact q11EdgeS003G031082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F04AtanDown = N3.frac (69674812445) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G031082F04AtanUp = N3.frac (34837406223) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G031082F04AtanH0 = N3.frac (255301372506814601118102426582033371649886741118130020552656205942487755692484180854567657509735708129038151782144106152399) (((99 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_67594f2e44d2f257
  have hBridge7 : q11EdgeS003G031082F04AtanP6 = N3.frac (13089097414297741843753266291215996656691800290855828373823866452637903594577672950022470376129791399361239759393089801445556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_81412b2e6a310189
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (69674812445 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69674812445 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G031082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((99 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (69674812445 : Int) * (255301372506814601118102426582033371649886741118130020552656205942487755692484180854567657509735708129038151782144106152399 : Int) * (((99 * 2 ^ 440 : Nat) : Int) : Int) = (17788075246363386817291273866402557576436838892897978771130316395608128834582816397171461358553831225409995083670333096130570911805555 : Int) * 1099511627776 * ((99 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanH0) = N3.frac (17788075246363386817291273866402557576436838892897978771130316395608128834582816397171461358553831225409995083670333096130570911805555) (((99 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (69674812445 : Int) * (13089097414297741843753266291215996656691800290855828373823866452637903594577672950022470376129791399361239759393089801445556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (911980407415529624350537323696615318038748239434776290481287242552273408450190681777365481992411820727468473038390458944761448814171142578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanP6) = N3.frac (911980407415529624350537323696615318038748239434776290481287242552273408450190681777365481992411820727468473038390458944761448814171142578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (911980407415529624350537323696615318038748239434776290481287242552273408450190681777365481992411820727468473038390458944761448814171142578125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (911980407415529624350537323696615318038748239434776290481287242552273408450190681777365481992411820727468473038390458944761448814171142578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanP6) / (13 : Rat)) = N3.frac (911980407415529624350537323696615318038748239434776290481287242552273408450190681777365481992411820727468473038390458944761448814171142578125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : ((17788075246363386817291273866402557576436838892897978771130316395608128834582816397171461358553831225409995083670333096130570911805555 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (911980407415529624350537323696615318038748239434776290481287242552273408450190681777365481992411820727468473038390458944761448814171142578125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanH0) - ((q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanP6) / (13 : Rat))) = N3.frac (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((99 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt37 : ((17788075246363386817291273866402557576436838892897978771130316395608128834582816397171461358553831225409995083670333096130570911805555 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (911980407415529624350537323696615318038748239434776290481287242552273408450190681777365481992411820727468473038390458944761448814171142578125 : Int) * ((99 * 2 ^ 440 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (279558024805495294729947798194746684325475881321152747800549674903824962755258170482182639091800136248655461394142378872252084313065326066142020715141120134215 : Int) * ((99 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanH0) + ((q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanP6) / (13 : Rat))) = N3.frac (279558024805495294729947798194746684325475881321152747800549674903824962755258170482182639091800136248655461394142378872252084313065326066142020715141120134215) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((34837406223 : Int) * 1099511627776 - (69674812445 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G031082F04AtanUp - q11EdgeS003G031082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt47 : ((279558024805495294729947798194746684325475881321152747800549674903824962755258170482182639091800136248655461394142378872252084313065326066142020715141120134215 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 520 : Nat) : Int)) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanH0) + ((q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G031082F04AtanUp - q11EdgeS003G031082F04AtanDown)) = N3.frac (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G031082F04AtanSeries.lo = N3.frac (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ece819a048dd2c3e
  have hBridge52 : q11EdgeS003G031082F04AtanSeries.hi = N3.frac (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a03d91bc7482f9e
  have hInt53 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt54 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanH0) - ((q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanP6) / (13 : Rat))) = q11EdgeS003G031082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt58 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanH0) + ((q11EdgeS003G031082F04AtanDown * q11EdgeS003G031082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G031082F04AtanUp - q11EdgeS003G031082F04AtanDown)) = q11EdgeS003G031082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_371c5e337a30871d : q11EdgeS003G031082F04AtanShifted.lo = N3.frac (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6d098a592809e9fe : q11EdgeS003G031082F04AtanShifted.hi = N3.frac (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727) (((1287 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F04AtanShifted_exact : atanS q11EdgeS003G031082F04AtanReduced = q11EdgeS003G031082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G031082F04AtanReduced q11EdgeS003G031082F04AtanRatio q11EdgeS003G031082F04AtanIndex q11EdgeS003G031082F04AtanSeries q11EdgeS003G031082F04AtanShifted
    q11EdgeS003G031082F04AtanIndex_exact q11EdgeS003G031082F04AtanRatio_exact q11EdgeS003G031082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F04AtanSeries.lo = N3.frac (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ece819a048dd2c3e
  have hBridge5 : q11EdgeS003G031082F04AtanSeries.hi = N3.frac (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a03d91bc7482f9e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt8 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt9 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G031082F04AtanSeries.lo) = N3.frac (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt13 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt14 : ((0 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) + (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727 : Int) * 1) * (((1287 * 2 ^ 520 : Nat) : Int) : Int) = (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727 : Int) * 1 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G031082F04AtanSeries.hi) = N3.frac (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727) (((1287 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G031082F04AtanShifted.lo = N3.frac (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_371c5e337a30871d
  have hBridge17 : q11EdgeS003G031082F04AtanShifted.hi = N3.frac (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d098a592809e9fe
  have hInt18 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt19 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt20 : (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G031082F04AtanSeries.lo) = q11EdgeS003G031082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt23 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt24 : (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) = (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G031082F04AtanSeries.hi) = q11EdgeS003G031082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G031082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_8bd6f91a1662d58a : q11EdgeS003G031082F04AtanPositive.lo = N3.frac (635092782849690534889864781822333097526345063347222590984022440672210523411841845823030981858341344663373402868923106598450302085913054739697451406808363753799829297557687401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0715656c5887793f : q11EdgeS003G031082F04AtanPositive.hi = N3.frac (635092782850073708925744378222415111018842332289709907130713346628008895247229892560504030705867111438572576253422792966415081253744418633988427857295931104829125880354419607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G031082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G031082F04AtanPositive_exact : atanP q11EdgeS003G031082F04AtanMagnitude = q11EdgeS003G031082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G031082F04AtanMagnitude q11EdgeS003G031082F04AtanReduced q11EdgeS003G031082F04AtanShifted q11EdgeS003G031082F04AtanPositive
    q11EdgeS003G031082F04AtanReduced_exact q11EdgeS003G031082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F04AtanMagnitude = N3.frac (8841291573735113180221) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (1 : Int) * 560262680825000000000 < (8841291573735113180221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8281028892910113180220 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G031082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G031082F04AtanShifted.lo = N3.frac (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_371c5e337a30871d
  have hBridge24 : q11EdgeS003G031082F04AtanShifted.hi = N3.frac (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727) (((1287 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6d098a592809e9fe
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt32 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (279558024809512985114204480196534799960219686356651193610159492774980697762296023910043677444894970203298175561025076132605334636731767610841264738330315590727 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (635092782849690534889864781822333097526345063347222590984022440672210523411841845823030981858341344663373402868923106598450302085913054739697451406808363753799829297557687401 : Int) * 100000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082F04AtanShifted.hi) = N3.frac (635092782849690534889864781822333097526345063347222590984022440672210523411841845823030981858341344663373402868923106598450302085913054739697451406808363753799829297557687401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((1287 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt42 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((1287 * 2 ^ 520 : Nat) : Int) - (279558024805495114157827129919881062919085789391319776128398266818119447460384145132047765954045144330290026896601874833494422711754455003375155509254889665465 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) = (635092782850073708925744378222415111018842332289709907130713346628008895247229892560504030705867111438572576253422792966415081253744418633988427857295931104829125880354419607 : Int) * 200000000000000000000 * ((1287 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082F04AtanShifted.lo) = N3.frac (635092782850073708925744378222415111018842332289709907130713346628008895247229892560504030705867111438572576253422792966415081253744418633988427857295931104829125880354419607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G031082F04AtanPositive.lo = N3.frac (635092782849690534889864781822333097526345063347222590984022440672210523411841845823030981858341344663373402868923106598450302085913054739697451406808363753799829297557687401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bd6f91a1662d58a
  have hBridge46 : q11EdgeS003G031082F04AtanPositive.hi = N3.frac (635092782850073708925744378222415111018842332289709907130713346628008895247229892560504030705867111438572576253422792966415081253744418633988427857295931104829125880354419607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0715656c5887793f
  have hInt47 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (635092782849690534889864781822333097526345063347222590984022440672210523411841845823030981858341344663373402868923106598450302085913054739697451406808363753799829297557687401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (635092782849690534889864781822333097526345063347222590984022440672210523411841845823030981858341344663373402868923106598450302085913054739697451406808363753799829297557687401 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G031082F04AtanShifted.hi) = q11EdgeS003G031082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (635092782850073708925744378222415111018842332289709907130713346628008895247229892560504030705867111438572576253422792966415081253744418633988427857295931104829125880354419607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) = (635092782850073708925744378222415111018842332289709907130713346628008895247229892560504030705867111438572576253422792966415081253744418633988427857295931104829125880354419607 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G031082F04AtanShifted.lo) = q11EdgeS003G031082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G031082F04AtanValue_exact : atanI q11EdgeS003G031082F04AtanArgument = q11EdgeS003G031082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G031082F04AtanArgument q11EdgeS003G031082F04AtanMagnitude q11EdgeS003G031082F04AtanPositive q11EdgeS003G031082F04AtanValue
    q11EdgeS003G031082F04AtanMagnitude_exact q11EdgeS003G031082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F04AtanArgument = N3.frac (8841291573735113180221) (560262680825000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (560262680825000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 560262680824999999999 rfl
  have hInt7 : (0 : Int) * 560262680825000000000 ≤ (8841291573735113180221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8841291573735113180221 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G031082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G031082F04AtanPositive.lo = N3.frac (635092782849690534889864781822333097526345063347222590984022440672210523411841845823030981858341344663373402868923106598450302085913054739697451406808363753799829297557687401) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8bd6f91a1662d58a
  have hBridge10 : q11EdgeS003G031082F04AtanPositive.hi = N3.frac (635092782850073708925744378222415111018842332289709907130713346628008895247229892560504030705867111438572576253422792966415081253744418633988427857295931104829125880354419607) (((122737884521484375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0715656c5887793f
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1657527052056 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) ≤ (635092782849690534889864781822333097526345063347222590984022440672210523411841845823030981858341344663373402868923106598450302085913054739697451406808363753799829297557687401 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 341314831181184326613607584335207708391647903984340708587168112179506759112798952664167659151984401801136838918960479930812882355801238350631809987074909028587535535676850176 rfl
  have hInt13 : (635092782849690534889864781822333097526345063347222590984022440672210523411841845823030981858341344663373402868923106598450302085913054739697451406808363753799829297557687401 : Int) * 1099511627776 < ((1657527052056 : Int)+1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 79970540055049132057089929646504302498633927341401729819331486894465660484482662549309201730359463224182277328256501208073378561654211735331571513677782171412464464323149823 rfl
  have hBridge14 : (rdn q11EdgeS003G031082F04AtanPositive.lo) = N3.frac (1657527052056) 1099511627776 := root129_rdn_cert (1657527052056 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1657527052058 : Int)-1) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) < (635092782850073708925744378222415111018842332289709907130713346628008895247229892560504030705867111438572576253422792966415081253744418633988427857295931104829125880354419607 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 341333767856425333742994465388762635690045175340244273576669435483558328447675412723307455371421931376723008474175141850564232716411698728736275466976492643696921888300204031 rfl
  have hInt17 : (635092782850073708925744378222415111018842332289709907130713346628008895247229892560504030705867111438572576253422792966415081253744418633988427857295931104829125880354419607 : Int) * 1099511627776 ≤ (1657527052058 : Int) * ((122737884521484375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 79951603379808124927703048592949375200236655985498164829830163590414091149606202490169405510921933648596107773041839288322028201043751357227106033776198556303078111699795968 rfl
  have hBridge18 : (rup q11EdgeS003G031082F04AtanPositive.hi) = N3.frac (1657527052058) 1099511627776 := root129_rup_cert (1657527052058 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G031082F04AtanValue.lo = N3.frac (207190881507) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G031082F04AtanValue.hi = N3.frac (828763526029) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1657527052056 : Int) * 137438953472 = (207190881507 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G031082F04AtanPositive.lo) = q11EdgeS003G031082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1657527052058 : Int) * 549755813888 = (828763526029 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G031082F04AtanPositive.hi) = q11EdgeS003G031082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G031082F04 : EV := ⟨⟨((951439488671 : Rat) / 137438953472), ((7611515909935 : Rat) / 1099511627776)⟩, ⟨((4223665052001 : Rat) / 2199023255552), ((4223665052167 : Rat) / 2199023255552)⟩, ⟨((207190881507 : Rat) / 137438953472), ((828763526029 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G031082F04AtU_exact : edge q11EdgeS003G031082F04U q11EdgeS003G031082Y = q11EdgeS003G031082F04 := by
  refine q11Edge082_exact q11EdgeS003G031082F04U q11EdgeS003G031082Y q11EdgeS003G031082F04LogArgument q11EdgeS003G031082F04AtanArgument q11EdgeS003G031082F04LogValue q11EdgeS003G031082F04AtanValue q11EdgeS003G031082F04
    q11EdgeS003G031082F04LogArgument_exact q11EdgeS003G031082F04AtanArgument_exact q11EdgeS003G031082F04LogValue_exact q11EdgeS003G031082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G031082F04U = N3.frac (8841291573735113180221) (1297885322022877645000) := rfl
  have hBridge5 : q11EdgeS003G031082Y = N3.frac (112052536165000000) (259577064404575529) := rfl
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
  have hInt17 : 0 < (1297885322022877645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1297885322022877644999 rfl
  have hInt18 : (0 : Int) * 1297885322022877645000 ≤ (8841291573735113180221 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8841291573735113180221 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G031082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (259577064404575529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259577064404575528 rfl
  have hInt22 : (0 : Int) * 259577064404575529 ≤ (112052536165000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112052536165000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G031082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G031082F04LogValue.lo = N3.frac (4223665052001) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G031082F04LogValue.hi = N3.frac (4223665052167) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4223665052001 : Int) * (2199023255552 : Int) = (4223665052001 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F04LogValue.lo) = N3.frac (4223665052001) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4223665052167 : Int) * (2199023255552 : Int) = (4223665052167 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F04LogValue.hi) = N3.frac (4223665052167) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G031082F04AtanValue.lo = N3.frac (207190881507) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G031082F04AtanValue.hi = N3.frac (828763526029) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4223665052001 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2024641796449 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F04LogValue.lo) - (1 : Rat)) = N3.frac (2024641796449) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8841291573735113180221 : Int) * (2024641796449 : Int) * (2854080006167904281131262935040000 : Int) = (17900448454776465894072982934835229 : Int) * 1297885322022877645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F04LogValue.lo) - (1 : Rat))) = N3.frac (17900448454776465894072982934835229) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (557437501204668804908449792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (112052536165000000 : Int) * (207190881507 : Int) * (557437501204668804908449792 : Int) = (362754120986271050010234375 : Int) * 259577064404575529 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G031082Y * q11EdgeS003G031082F04AtanValue.lo) = N3.frac (362754120986271050010234375) (557437501204668804908449792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (557437501204668804908449792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2854080006167904281131262935040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17900448454776465894072982934835229 : Int) * 557437501204668804908449792 + (362754120986271050010234375 : Int) * 2854080006167904281131262935040000) * (2854080006167904281131262935040000 : Int) = (19757749554226173670125382934835229 : Int) * 2854080006167904281131262935040000 * 557437501204668804908449792 := rfl
  have hBridge57 : ((q11EdgeS003G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F04AtanValue.lo)) = N3.frac (19757749554226173670125382934835229) (2854080006167904281131262935040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4223665052167 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2024641796615 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F04LogValue.hi) - (1 : Rat)) = N3.frac (2024641796615) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1297885322022877645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (570816001233580856226252587008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8841291573735113180221 : Int) * (2024641796615 : Int) * (570816001233580856226252587008000 : Int) = (3580089691248824059062602344550383 : Int) * 1297885322022877645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F04LogValue.hi) - (1 : Rat))) = N3.frac (3580089691248824059062602344550383) (570816001233580856226252587008000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (259577064404575529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2229750004818675219633799168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (112052536165000000 : Int) * (828763526029 : Int) * (2229750004818675219633799168 : Int) = (1451016483946835020918515625 : Int) * 259577064404575529 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G031082Y * q11EdgeS003G031082F04AtanValue.hi) = N3.frac (1451016483946835020918515625) (2229750004818675219633799168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (570816001233580856226252587008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2229750004818675219633799168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (570816001233580856226252587008000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3580089691248824059062602344550383 : Int) * 2229750004818675219633799168 + (1451016483946835020918515625 : Int) * 570816001233580856226252587008000) * (570816001233580856226252587008000 : Int) = (3951549911139213824417742344550383 : Int) * 570816001233580856226252587008000 * 2229750004818675219633799168 := rfl
  have hBridge77 : ((q11EdgeS003G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F04AtanValue.hi)) = N3.frac (3951549911139213824417742344550383) (570816001233580856226252587008000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2854080006167904281131262935040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7611515909368 : Int) * 2854080006167904281131262935040000 ≤ (19757749554226173670125382934835229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1635588814026729920716460685000704 rfl
  have hInt80 : (19757749554226173670125382934835229 : Int) * 1099511627776 < ((7611515909368 : Int)+1) * 2854080006167904281131262935040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1218491192141174360414802250039295 rfl
  have hBridge81 : (rdn ((q11EdgeS003G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F04AtanValue.lo))) = N3.frac (7611515909368) 1099511627776 := root129_rdn_cert (7611515909368 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (570816001233580856226252587008000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7611515909935 : Int)-1) * 570816001233580856226252587008000 < (3951549911139213824417742344550383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478689274346351492435628636766207 rfl
  have hInt84 : (3951549911139213824417742344550383 : Int) * 1099511627776 ≤ (7611515909935 : Int) * 570816001233580856226252587008000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92126726887229363790623950241792 rfl
  have hBridge85 : (rup ((q11EdgeS003G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F04AtanValue.hi))) = N3.frac (7611515909935) 1099511627776 := root129_rup_cert (7611515909935 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G031082F04.g.lo = N3.frac (951439488671) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7611515909368 : Int) * 137438953472 = (951439488671 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F04AtanValue.lo))) = q11EdgeS003G031082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G031082F04.g.hi = N3.frac (7611515909935) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7611515909935 : Int) * 1099511627776 = (7611515909935 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G031082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G031082Y * q11EdgeS003G031082F04AtanValue.hi))) = q11EdgeS003G031082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G031082F04.l.lo = N3.frac (4223665052001) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4223665052001 : Int) * 2199023255552 = (4223665052001 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F04LogValue.lo) = q11EdgeS003G031082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G031082F04.l.hi = N3.frac (4223665052167) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4223665052167 : Int) * 2199023255552 = (4223665052167 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G031082F04LogValue.hi) = q11EdgeS003G031082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G031082F04.a.lo = N3.frac (207190881507) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (207190881507 : Int) * 137438953472 = (207190881507 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G031082F04AtanValue.lo = q11EdgeS003G031082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G031082F04.a.hi = N3.frac (828763526029) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (828763526029 : Int) * 549755813888 = (828763526029 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G031082F04AtanValue.hi = q11EdgeS003G031082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G031082F04_exact : edge (q11EdgeS003G031082X + frequencyEdge 4) q11EdgeS003G031082Y = q11EdgeS003G031082F04 := by
  rw [q11EdgeS003G031082F04U_exact]
  exact q11EdgeS003G031082F04AtU_exact

end Li2Lean.P0.Q11Data
end
