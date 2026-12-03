/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G019.Coordinates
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
def q11EdgeS003G019082P07U : Rat := ((196627423358094430507 : Rat) / 159066285007767855625)
def q11EdgeS003G019082P07LogArgument : Rat := ((40969981149136332326198123707132652277049 : Rat) / 25302083026172432873430545831010844140625)
def q11EdgeS003G019082P07AtanArgument : Rat := ((196627423358094430507 : Rat) / 48037876021875000000)
theorem q11EdgeS003G019082P07U_exact : q11EdgeS003G019082X - pinnedEdge 7 = q11EdgeS003G019082P07U := by
  have hBridge1 : q11EdgeS003G019082X = N3.frac (3004615951934666144681) (1272530280062142845000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1272530280062142845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (159066285007767855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3004615951934666144681 : Int) * 32 - (36 : Int) * 1272530280062142845000) * (159066285007767855625 : Int) = (196627423358094430507 : Int) * 1272530280062142845000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G019082X - pinnedEdge 7) = N3.frac (196627423358094430507) (159066285007767855625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G019082P07U = N3.frac (196627423358094430507) (159066285007767855625) := rfl
  have hInt9 : (159066285007767855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (159066285007767855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (196627423358094430507 : Int) * 159066285007767855625 = (196627423358094430507 : Int) * 159066285007767855625 := rfl
  have hBridge12 : (q11EdgeS003G019082X - pinnedEdge 7) = q11EdgeS003G019082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G019082P07LogArgument_exact : q11EdgeS003G019082P07U ^ 2 + q11EdgeS003G019082Y ^ 2 = q11EdgeS003G019082P07LogArgument := by
  have hBridge1 : q11EdgeS003G019082P07U = N3.frac (196627423358094430507) (159066285007767855625) := rfl
  have hInt2 : (159066285007767855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (159066285007767855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25302083026172432873430545831010844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (196627423358094430507 : Int) * (196627423358094430507 : Int) * (25302083026172432873430545831010844140625 : Int) = (38662343616443299250719608082132652277049 : Int) * 159066285007767855625 * 159066285007767855625 := rfl
  have hBridge6 : (q11EdgeS003G019082P07U * q11EdgeS003G019082P07U) = N3.frac (38662343616443299250719608082132652277049) (25302083026172432873430545831010844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07U ^ 2) = (q11EdgeS003G019082P07U * q11EdgeS003G019082P07U) := pow_two q11EdgeS003G019082P07U
  have hBridge8 : (q11EdgeS003G019082P07U ^ 2) = N3.frac (38662343616443299250719608082132652277049) (25302083026172432873430545831010844140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt10 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (76860601635000000 : Int) * (76860601635000000 : Int) * (64773332547001428155982197327387761 : Int) = (5907552083694164673225000000000000 : Int) * 254506056012428569 * 254506056012428569 := rfl
  have hBridge14 : (q11EdgeS003G019082Y * q11EdgeS003G019082Y) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G019082Y ^ 2) = (q11EdgeS003G019082Y * q11EdgeS003G019082Y) := pow_two q11EdgeS003G019082Y
  have hBridge16 : (q11EdgeS003G019082Y ^ 2) = N3.frac (5907552083694164673225000000000000) (64773332547001428155982197327387761) := hBridge15.trans hBridge14
  have hInt17 : (25302083026172432873430545831010844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (64773332547001428155982197327387761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25302083026172432873430545831010844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((38662343616443299250719608082132652277049 : Int) * 64773332547001428155982197327387761 + (5907552083694164673225000000000000 : Int) * 25302083026172432873430545831010844140625) * (25302083026172432873430545831010844140625 : Int) = (40969981149136332326198123707132652277049 : Int) * 25302083026172432873430545831010844140625 * 64773332547001428155982197327387761 := rfl
  have hBridge21 : ((q11EdgeS003G019082P07U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = N3.frac (40969981149136332326198123707132652277049) (25302083026172432873430545831010844140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G019082P07LogArgument = N3.frac (40969981149136332326198123707132652277049) (25302083026172432873430545831010844140625) := rfl
  have hInt23 : (25302083026172432873430545831010844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25302083026172432873430545831010844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40969981149136332326198123707132652277049 : Int) * 25302083026172432873430545831010844140625 = (40969981149136332326198123707132652277049 : Int) * 25302083026172432873430545831010844140625 := rfl
  have hBridge26 : ((q11EdgeS003G019082P07U ^ 2) + (q11EdgeS003G019082Y ^ 2)) = q11EdgeS003G019082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G019082P07AtanArgument_exact : q11EdgeS003G019082P07U / q11EdgeS003G019082Y = q11EdgeS003G019082P07AtanArgument := by
  have hBridge1 : q11EdgeS003G019082P07U = N3.frac (196627423358094430507) (159066285007767855625) := rfl
  have hBridge2 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
  have hInt3 : (159066285007767855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (48037876021875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (76860601635000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (196627423358094430507 : Int) * 254506056012428569 * (48037876021875000000 : Int) = (196627423358094430507 : Int) * 159066285007767855625 * (76860601635000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G019082P07U / q11EdgeS003G019082Y) = N3.frac (196627423358094430507) (48037876021875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G019082P07AtanArgument = N3.frac (196627423358094430507) (48037876021875000000) := rfl
  have hInt10 : (48037876021875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (48037876021875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196627423358094430507 : Int) * 48037876021875000000 = (196627423358094430507 : Int) * 48037876021875000000 := rfl
  have hBridge13 : (q11EdgeS003G019082P07U / q11EdgeS003G019082Y) = q11EdgeS003G019082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G019082P07LogK : Int := 1
def q11EdgeS003G019082P07LogDown : Rat := ((222545761433 : Rat) / 274877906944)
def q11EdgeS003G019082P07LogUp : Rat := ((890183045733 : Rat) / 1099511627776)
def q11EdgeS003G019082P07LogY : Rat := ((-52332145511 : Rat) / 497423668377)
theorem q11EdgeS003G019082P07LogK_exact : logRed q11EdgeS003G019082P07LogArgument = q11EdgeS003G019082P07LogK := by
  have hBridge1 : q11EdgeS003G019082P07LogArgument = N3.frac (40969981149136332326198123707132652277049) (25302083026172432873430545831010844140625) := rfl
  have hInt2 : (25302083026172432873430545831010844140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1258368722333759466234691282634369645449 : Int) * 40969981149136332326198123707132652277049 + (-2037592825039271885889484750863107616384 : Int) * 25302083026172432873430545831010844140625 = 1 := rfl
  have hBridge4 : q11EdgeS003G019082P07LogArgument.num = (40969981149136332326198123707132652277049 : Int) ∧ q11EdgeS003G019082P07LogArgument.den = (25302083026172432873430545831010844140625 : Nat) := N3.canonical hInt2 (1258368722333759466234691282634369645449) (-2037592825039271885889484750863107616384) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40969981149136332326198123707132652277049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40969981149136332326198123707132652277049 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40969981149136332326198123707132652277049 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 25302083026172432873430545831010844140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25302083026172432873430545831010844140625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25302083026172432873430545831010844140625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (25302083026172432873430545831010844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25302083026172432873430545831010844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40969981149136332326198123707132652277049 : Int) * 1 * (25302083026172432873430545831010844140625 : Int) = (40969981149136332326198123707132652277049 : Int) * 25302083026172432873430545831010844140625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS003G019082P07LogArgument / pow2z (0 : Int)) = N3.frac (40969981149136332326198123707132652277049) (25302083026172432873430545831010844140625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (25302083026172432873430545831010844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25302083026172432873430545831010844140624 rfl
  have hInt41 : (4 : Int) * 25302083026172432873430545831010844140625 < (40969981149136332326198123707132652277049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21701611342719265484872187797354580268646 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G019082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS003G019082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G019082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40969981149136332326198123707132652277049 : Int) - (Nat.log2 25302083026172432873430545831010844140625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G019082P07LogArgument (0) he hBridge42
theorem q11EdgeS003G019082P07LogDown_exact : rdn (q11EdgeS003G019082P07LogArgument / pow2z q11EdgeS003G019082P07LogK) = q11EdgeS003G019082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G019082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P07LogArgument = N3.frac (40969981149136332326198123707132652277049) (25302083026172432873430545831010844140625) := rfl
  have hInt10 : (25302083026172432873430545831010844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50604166052344865746861091662021688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40969981149136332326198123707132652277049 : Int) * 1 * (50604166052344865746861091662021688281250 : Int) = (40969981149136332326198123707132652277049 : Int) * 25302083026172432873430545831010844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P07LogArgument / pow2z q11EdgeS003G019082P07LogK) = N3.frac (40969981149136332326198123707132652277049) (50604166052344865746861091662021688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50604166052344865746861091662021688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (890183045732 : Int) * 50604166052344865746861091662021688281250 ≤ (40969981149136332326198123707132652277049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34692241547140112281541579854521687588024 rfl
  have hInt18 : (40969981149136332326198123707132652277049 : Int) * 1099511627776 < ((890183045732 : Int)+1) * 50604166052344865746861091662021688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15911924505204753465319511807500000693225 rfl
  have hBridge19 : (rdn (q11EdgeS003G019082P07LogArgument / pow2z q11EdgeS003G019082P07LogK)) = N3.frac (890183045732) 1099511627776 := root129_rdn_cert (890183045732 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P07LogDown = N3.frac (222545761433) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (890183045732 : Int) * 274877906944 = (222545761433 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G019082P07LogArgument / pow2z q11EdgeS003G019082P07LogK)) = q11EdgeS003G019082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P07LogUp_exact : rup (q11EdgeS003G019082P07LogArgument / pow2z q11EdgeS003G019082P07LogK) = q11EdgeS003G019082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G019082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G019082P07LogK]
  have hBridge8 : pow2z q11EdgeS003G019082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P07LogArgument = N3.frac (40969981149136332326198123707132652277049) (25302083026172432873430545831010844140625) := rfl
  have hInt10 : (25302083026172432873430545831010844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50604166052344865746861091662021688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40969981149136332326198123707132652277049 : Int) * 1 * (50604166052344865746861091662021688281250 : Int) = (40969981149136332326198123707132652277049 : Int) * 25302083026172432873430545831010844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P07LogArgument / pow2z q11EdgeS003G019082P07LogK) = N3.frac (40969981149136332326198123707132652277049) (50604166052344865746861091662021688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50604166052344865746861091662021688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((890183045733 : Int)-1) * 50604166052344865746861091662021688281250 < (40969981149136332326198123707132652277049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34692241547140112281541579854521687588023 rfl
  have hInt18 : (40969981149136332326198123707132652277049 : Int) * 1099511627776 ≤ (890183045733 : Int) * 50604166052344865746861091662021688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15911924505204753465319511807500000693226 rfl
  have hBridge19 : (rup (q11EdgeS003G019082P07LogArgument / pow2z q11EdgeS003G019082P07LogK)) = N3.frac (890183045733) 1099511627776 := root129_rup_cert (890183045733 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G019082P07LogUp = N3.frac (890183045733) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (890183045733 : Int) * 1099511627776 = (890183045733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G019082P07LogArgument / pow2z q11EdgeS003G019082P07LogK)) = q11EdgeS003G019082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G019082P07LogY_exact : logCoordinate q11EdgeS003G019082P07LogDown = q11EdgeS003G019082P07LogY := by
  have hBridge1 : q11EdgeS003G019082P07LogDown = N3.frac (222545761433) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((222545761433 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-52332145511 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G019082P07LogDown - (1 : Rat)) = N3.frac (-52332145511) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((222545761433 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (497423668377 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G019082P07LogDown + (1 : Rat)) = N3.frac (497423668377) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-52332145511 : Int) * 274877906944 * (497423668377 : Int) = (-52332145511 : Int) * 274877906944 * (497423668377 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G019082P07LogDown - (1 : Rat)) / (q11EdgeS003G019082P07LogDown + (1 : Rat))) = N3.frac (-52332145511) (497423668377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G019082P07LogDown = ((q11EdgeS003G019082P07LogDown - (1 : Rat)) / (q11EdgeS003G019082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G019082P07LogDown = N3.frac (-52332145511) (497423668377) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hInt23 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-52332145511 : Int) * 497423668377 = (-52332145511 : Int) * 497423668377 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G019082P07LogDown = q11EdgeS003G019082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G019082P07LogH0 : Rat := ((119457654976838720323233172806328325180568729872422455090446134813009441949186463317356725608476166111068023991177271236 : Rat) / 119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955)
def q11EdgeS003G019082P07LogH1 : Rat := ((161408820484517640327981584555367728204695018656822186102722411847245672206348739551429674519961 : Rat) / 481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395)
def q11EdgeS003G019082P07LogH2 : Rat := ((391902255412620032537684539531355610241026631393732573593308922135033376 : Rat) / 1944008460817031163318771839108422047174952107937149904383184779903481755)
def q11EdgeS003G019082P07LogH3 : Rat := ((226429762037194463612611544510595614676067915805 : Rat) / 1571358410642035386189988348291271640645472735119)
def q11EdgeS003G019082P07LogH4 : Rat := ((101717823909704024630204 : Rat) / 907244454825982789318473)
def q11EdgeS003G019082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P07LogP1 : Rat := ((2738653453784477451121 : Rat) / 247430305861631669814129)
def q11EdgeS003G019082P07LogP2 : Rat := ((7500222739925646970241735612943300944156641 : Rat) / 61221756258780599461947597985374219765408028641)
def q11EdgeS003G019082P07LogP3 : Rat := ((20540510910850249656168151897372355514789678388895407490645044561 : Rat) / 15148117876496346727159261083961730237726899542367401852336504778468689)
def q11EdgeS003G019082P07LogP4 : Rat := ((56253341148497779030843865855564601493550170720197939301017123543245394342362744402881 : Rat) / 3748103439409541502553572915178297542264626084357401357976910006720889816759463066101876306881)
def q11EdgeS003G019082P07LogP5 : Rat := ((154058407023249905986865151181456672672971492785623930958130236099295179482038701307425713560055496009079601 : Rat) / 927394380414136499021512149635358697013996530544767559523801319928820059954293334923054054501621341576886670233721649)
def q11EdgeS003G019082P07LogP6 : Rat := ((421912588478758152778214270162842198089693570826303857927477670946734485141877064679888982384561281020540550899022406265675682721 : Rat) / 229465475200228188836996955123385355392552271213953741021885348294821370706834120170906592712678721565898283852626603591156317460011753378721)
theorem q11EdgeS003G019082P07LogH6_exact : hsum (q11EdgeS003G019082P07LogY ^ 2) 6 0 = q11EdgeS003G019082P07LogH6 := by
  have hBridge1 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hInt2 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52332145511 : Int) * (-52332145511 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 497423668377 * 497423668377 := rfl
  have hBridge6 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07LogY ^ 2) = (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) := pow_two q11EdgeS003G019082P07LogY
  have hBridge8 : (q11EdgeS003G019082P07LogY ^ 2) = N3.frac (2738653453784477451121) (247430305861631669814129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G019082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G019082P07LogH5_exact : hsum (q11EdgeS003G019082P07LogY ^ 2) 5 1 = q11EdgeS003G019082P07LogH5 := by
  have hBridge1 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hInt2 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52332145511 : Int) * (-52332145511 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 497423668377 * 497423668377 := rfl
  have hBridge6 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07LogY ^ 2) = (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) := pow_two q11EdgeS003G019082P07LogY
  have hBridge8 : (q11EdgeS003G019082P07LogY ^ 2) = N3.frac (2738653453784477451121) (247430305861631669814129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2738653453784477451121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 247430305861631669814129 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH6)) = q11EdgeS003G019082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P07LogY ^ 2) 5 0 q11EdgeS003G019082P07LogH6 q11EdgeS003G019082P07LogH5 q11EdgeS003G019082P07LogH6_exact hBridge32
theorem q11EdgeS003G019082P07LogH4_exact : hsum (q11EdgeS003G019082P07LogY ^ 2) 4 2 = q11EdgeS003G019082P07LogH4 := by
  have hBridge1 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hInt2 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52332145511 : Int) * (-52332145511 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 497423668377 * 497423668377 := rfl
  have hBridge6 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07LogY ^ 2) = (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) := pow_two q11EdgeS003G019082P07LogY
  have hBridge8 : (q11EdgeS003G019082P07LogY ^ 2) = N3.frac (2738653453784477451121) (247430305861631669814129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P07LogH4 = N3.frac (101717823909704024630204) (907244454825982789318473) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2721733364477948367955419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2738653453784477451121 : Int) * (1 : Int) * (2721733364477948367955419 : Int) = (2738653453784477451121 : Int) * 247430305861631669814129 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH5) = N3.frac (2738653453784477451121) (2721733364477948367955419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2721733364477948367955419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (907244454825982789318473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2721733364477948367955419 + (2738653453784477451121 : Int) * 9) * (907244454825982789318473 : Int) = (101717823909704024630204 : Int) * 9 * 2721733364477948367955419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH5)) = N3.frac (101717823909704024630204) (907244454825982789318473) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (907244454825982789318473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (907244454825982789318473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101717823909704024630204 : Int) * 907244454825982789318473 = (101717823909704024630204 : Int) * 907244454825982789318473 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH5)) = q11EdgeS003G019082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P07LogY ^ 2) 4 1 q11EdgeS003G019082P07LogH5 q11EdgeS003G019082P07LogH4 q11EdgeS003G019082P07LogH5_exact hBridge32
theorem q11EdgeS003G019082P07LogH3_exact : hsum (q11EdgeS003G019082P07LogY ^ 2) 3 3 = q11EdgeS003G019082P07LogH3 := by
  have hBridge1 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hInt2 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52332145511 : Int) * (-52332145511 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 497423668377 * 497423668377 := rfl
  have hBridge6 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07LogY ^ 2) = (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) := pow_two q11EdgeS003G019082P07LogY
  have hBridge8 : (q11EdgeS003G019082P07LogY ^ 2) = N3.frac (2738653453784477451121) (247430305861631669814129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P07LogH3 = N3.frac (226429762037194463612611544510595614676067915805) (1571358410642035386189988348291271640645472735119) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P07LogH4 = N3.frac (101717823909704024630204) (907244454825982789318473) := rfl
  have hInt19 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (907244454825982789318473 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (224479772948862198027141192613038805806496105017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2738653453784477451121 : Int) * (101717823909704024630204 : Int) * (224479772948862198027141192613038805806496105017 : Int) = (278569869761752226495764556793829838510258684 : Int) * 247430305861631669814129 * 907244454825982789318473 := rfl
  have hBridge23 : ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH4) = N3.frac (278569869761752226495764556793829838510258684) (224479772948862198027141192613038805806496105017) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (224479772948862198027141192613038805806496105017 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1571358410642035386189988348291271640645472735119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 224479772948862198027141192613038805806496105017 + (278569869761752226495764556793829838510258684 : Int) * 7) * (1571358410642035386189988348291271640645472735119 : Int) = (226429762037194463612611544510595614676067915805 : Int) * 7 * 224479772948862198027141192613038805806496105017 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH4)) = N3.frac (226429762037194463612611544510595614676067915805) (1571358410642035386189988348291271640645472735119) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1571358410642035386189988348291271640645472735119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1571358410642035386189988348291271640645472735119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (226429762037194463612611544510595614676067915805 : Int) * 1571358410642035386189988348291271640645472735119 = (226429762037194463612611544510595614676067915805 : Int) * 1571358410642035386189988348291271640645472735119 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH4)) = q11EdgeS003G019082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P07LogY ^ 2) 3 2 q11EdgeS003G019082P07LogH4 q11EdgeS003G019082P07LogH3 q11EdgeS003G019082P07LogH4_exact hBridge32
theorem q11EdgeS003G019082P07LogH2_exact : hsum (q11EdgeS003G019082P07LogY ^ 2) 2 4 = q11EdgeS003G019082P07LogH2 := by
  have hBridge1 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hInt2 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52332145511 : Int) * (-52332145511 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 497423668377 * 497423668377 := rfl
  have hBridge6 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07LogY ^ 2) = (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) := pow_two q11EdgeS003G019082P07LogY
  have hBridge8 : (q11EdgeS003G019082P07LogY ^ 2) = N3.frac (2738653453784477451121) (247430305861631669814129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P07LogH2 = N3.frac (391902255412620032537684539531355610241026631393732573593308922135033376) (1944008460817031163318771839108422047174952107937149904383184779903481755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P07LogH3 = N3.frac (226429762037194463612611544510595614676067915805) (1571358410642035386189988348291271640645472735119) := rfl
  have hInt19 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1571358410642035386189988348291271640645472735119 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (388801692163406232663754367821684409434990421587429980876636955980696351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2738653453784477451121 : Int) * (226429762037194463612611544510595614676067915805 : Int) * (388801692163406232663754367821684409434990421587429980876636955980696351 : Int) = (620112649842759974786034341934240161207241961260518543334393230867405 : Int) * 247430305861631669814129 * 1571358410642035386189988348291271640645472735119 := rfl
  have hBridge23 : ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH3) = N3.frac (620112649842759974786034341934240161207241961260518543334393230867405) (388801692163406232663754367821684409434990421587429980876636955980696351) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (388801692163406232663754367821684409434990421587429980876636955980696351 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1944008460817031163318771839108422047174952107937149904383184779903481755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 388801692163406232663754367821684409434990421587429980876636955980696351 + (620112649842759974786034341934240161207241961260518543334393230867405 : Int) * 5) * (1944008460817031163318771839108422047174952107937149904383184779903481755 : Int) = (391902255412620032537684539531355610241026631393732573593308922135033376 : Int) * 5 * 388801692163406232663754367821684409434990421587429980876636955980696351 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH3)) = N3.frac (391902255412620032537684539531355610241026631393732573593308922135033376) (1944008460817031163318771839108422047174952107937149904383184779903481755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1944008460817031163318771839108422047174952107937149904383184779903481755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1944008460817031163318771839108422047174952107937149904383184779903481755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (391902255412620032537684539531355610241026631393732573593308922135033376 : Int) * 1944008460817031163318771839108422047174952107937149904383184779903481755 = (391902255412620032537684539531355610241026631393732573593308922135033376 : Int) * 1944008460817031163318771839108422047174952107937149904383184779903481755 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH3)) = q11EdgeS003G019082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P07LogY ^ 2) 2 3 q11EdgeS003G019082P07LogH3 q11EdgeS003G019082P07LogH2 q11EdgeS003G019082P07LogH3_exact hBridge32
theorem q11EdgeS003G019082P07LogH1_exact : hsum (q11EdgeS003G019082P07LogY ^ 2) 1 5 = q11EdgeS003G019082P07LogH1 := by
  have hBridge1 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hInt2 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52332145511 : Int) * (-52332145511 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 497423668377 * 497423668377 := rfl
  have hBridge6 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07LogY ^ 2) = (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) := pow_two q11EdgeS003G019082P07LogY
  have hBridge8 : (q11EdgeS003G019082P07LogY ^ 2) = N3.frac (2738653453784477451121) (247430305861631669814129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P07LogH1 = N3.frac (161408820484517640327981584555367728204695018656822186102722411847245672206348739551429674519961) (481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P07LogH2 = N3.frac (391902255412620032537684539531355610241026631393732573593308922135033376) (1944008460817031163318771839108422047174952107937149904383184779903481755) := rfl
  have hInt19 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1944008460817031163318771839108422047174952107937149904383184779903481755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2738653453784477451121 : Int) * (391902255412620032537684539531355610241026631393732573593308922135033376 : Int) * (481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395 : Int) = (1073284465331698274300965406073888896708236159311128011487928226407607822749486168182743614496 : Int) * 247430305861631669814129 * 1944008460817031163318771839108422047174952107937149904383184779903481755 := rfl
  have hBridge23 : ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH2) = N3.frac (1073284465331698274300965406073888896708236159311128011487928226407607822749486168182743614496) (481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395 + (1073284465331698274300965406073888896708236159311128011487928226407607822749486168182743614496 : Int) * 3) * (481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395 : Int) = (161408820484517640327981584555367728204695018656822186102722411847245672206348739551429674519961 : Int) * 3 * 481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH2)) = N3.frac (161408820484517640327981584555367728204695018656822186102722411847245672206348739551429674519961) (481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161408820484517640327981584555367728204695018656822186102722411847245672206348739551429674519961 : Int) * 481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395 = (161408820484517640327981584555367728204695018656822186102722411847245672206348739551429674519961 : Int) * 481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH2)) = q11EdgeS003G019082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P07LogY ^ 2) 1 4 q11EdgeS003G019082P07LogH2 q11EdgeS003G019082P07LogH1 q11EdgeS003G019082P07LogH2_exact hBridge32
theorem q11EdgeS003G019082P07LogH0_exact : hsum (q11EdgeS003G019082P07LogY ^ 2) 0 6 = q11EdgeS003G019082P07LogH0 := by
  have hBridge1 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hInt2 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-52332145511 : Int) * (-52332145511 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 497423668377 * 497423668377 := rfl
  have hBridge6 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07LogY ^ 2) = (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) := pow_two q11EdgeS003G019082P07LogY
  have hBridge8 : (q11EdgeS003G019082P07LogY ^ 2) = N3.frac (2738653453784477451121) (247430305861631669814129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G019082P07LogH0 = N3.frac (119457654976838720323233172806328325180568729872422455090446134813009441949186463317356725608476166111068023991177271236) (119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G019082P07LogH1 = N3.frac (161408820484517640327981584555367728204695018656822186102722411847245672206348739551429674519961) (481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395) := rfl
  have hInt19 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2738653453784477451121 : Int) * (161408820484517640327981584555367728204695018656822186102722411847245672206348739551429674519961 : Int) * (119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955 : Int) = (442042823691202948805780269790625730439175119177284951558298755477534255052152002231455280768093942034234644516326281 : Int) * 247430305861631669814129 * 481006608057557826161041857447881517923960347492533174273703450862514193150797760149740792716395 := rfl
  have hBridge23 : ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH1) = N3.frac (442042823691202948805780269790625730439175119177284951558298755477534255052152002231455280768093942034234644516326281) (119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955 + (442042823691202948805780269790625730439175119177284951558298755477534255052152002231455280768093942034234644516326281 : Int) * 1) * (119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955 : Int) = (119457654976838720323233172806328325180568729872422455090446134813009441949186463317356725608476166111068023991177271236 : Int) * 1 * 119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH1)) = N3.frac (119457654976838720323233172806328325180568729872422455090446134813009441949186463317356725608476166111068023991177271236) (119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (119457654976838720323233172806328325180568729872422455090446134813009441949186463317356725608476166111068023991177271236 : Int) * 119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955 = (119457654976838720323233172806328325180568729872422455090446134813009441949186463317356725608476166111068023991177271236 : Int) * 119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G019082P07LogY ^ 2) * q11EdgeS003G019082P07LogH1)) = q11EdgeS003G019082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G019082P07LogY ^ 2) 0 5 q11EdgeS003G019082P07LogH1 q11EdgeS003G019082P07LogH0 q11EdgeS003G019082P07LogH1_exact hBridge32
theorem q11EdgeS003G019082P07LogP0_exact : (q11EdgeS003G019082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P07LogP0 := by
  have hBridge1 : q11EdgeS003G019082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G019082P07LogP1_exact : (q11EdgeS003G019082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P07LogP1 := by
  have hBridge1 : q11EdgeS003G019082P07LogP1 = N3.frac (2738653453784477451121) (247430305861631669814129) := rfl
  have hBridge2 : q11EdgeS003G019082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hInt4 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52332145511 : Int) * (-52332145511 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 497423668377 * 497423668377 := rfl
  have hBridge8 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P07LogY ^ 2) = (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) := pow_two q11EdgeS003G019082P07LogY
  have hBridge10 : (q11EdgeS003G019082P07LogY ^ 2) = N3.frac (2738653453784477451121) (247430305861631669814129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2738653453784477451121 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 1 * 247430305861631669814129 := rfl
  have hBridge15 : (q11EdgeS003G019082P07LogP0 * (q11EdgeS003G019082P07LogY ^ 2)) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2738653453784477451121 : Int) * 247430305861631669814129 = (2738653453784477451121 : Int) * 247430305861631669814129 := rfl
  have hBridge19 : (q11EdgeS003G019082P07LogP0 * (q11EdgeS003G019082P07LogY ^ 2)) = q11EdgeS003G019082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P07LogY ^ 2) 0 q11EdgeS003G019082P07LogP0 q11EdgeS003G019082P07LogP1 q11EdgeS003G019082P07LogP0_exact hBridge19
theorem q11EdgeS003G019082P07LogP2_exact : (q11EdgeS003G019082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P07LogP2 := by
  have hBridge1 : q11EdgeS003G019082P07LogP2 = N3.frac (7500222739925646970241735612943300944156641) (61221756258780599461947597985374219765408028641) := rfl
  have hBridge2 : q11EdgeS003G019082P07LogP1 = N3.frac (2738653453784477451121) (247430305861631669814129) := rfl
  have hBridge3 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hInt4 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52332145511 : Int) * (-52332145511 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 497423668377 * 497423668377 := rfl
  have hBridge8 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P07LogY ^ 2) = (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) := pow_two q11EdgeS003G019082P07LogY
  have hBridge10 : (q11EdgeS003G019082P07LogY ^ 2) = N3.frac (2738653453784477451121) (247430305861631669814129) := hBridge9.trans hBridge8
  have hInt11 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (61221756258780599461947597985374219765408028641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2738653453784477451121 : Int) * (2738653453784477451121 : Int) * (61221756258780599461947597985374219765408028641 : Int) = (7500222739925646970241735612943300944156641 : Int) * 247430305861631669814129 * 247430305861631669814129 := rfl
  have hBridge15 : (q11EdgeS003G019082P07LogP1 * (q11EdgeS003G019082P07LogY ^ 2)) = N3.frac (7500222739925646970241735612943300944156641) (61221756258780599461947597985374219765408028641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (61221756258780599461947597985374219765408028641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (61221756258780599461947597985374219765408028641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7500222739925646970241735612943300944156641 : Int) * 61221756258780599461947597985374219765408028641 = (7500222739925646970241735612943300944156641 : Int) * 61221756258780599461947597985374219765408028641 := rfl
  have hBridge19 : (q11EdgeS003G019082P07LogP1 * (q11EdgeS003G019082P07LogY ^ 2)) = q11EdgeS003G019082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P07LogY ^ 2) 1 q11EdgeS003G019082P07LogP1 q11EdgeS003G019082P07LogP2 q11EdgeS003G019082P07LogP1_exact hBridge19
theorem q11EdgeS003G019082P07LogP3_exact : (q11EdgeS003G019082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P07LogP3 := by
  have hBridge1 : q11EdgeS003G019082P07LogP3 = N3.frac (20540510910850249656168151897372355514789678388895407490645044561) (15148117876496346727159261083961730237726899542367401852336504778468689) := rfl
  have hBridge2 : q11EdgeS003G019082P07LogP2 = N3.frac (7500222739925646970241735612943300944156641) (61221756258780599461947597985374219765408028641) := rfl
  have hBridge3 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hInt4 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52332145511 : Int) * (-52332145511 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 497423668377 * 497423668377 := rfl
  have hBridge8 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P07LogY ^ 2) = (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) := pow_two q11EdgeS003G019082P07LogY
  have hBridge10 : (q11EdgeS003G019082P07LogY ^ 2) = N3.frac (2738653453784477451121) (247430305861631669814129) := hBridge9.trans hBridge8
  have hInt11 : (61221756258780599461947597985374219765408028641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15148117876496346727159261083961730237726899542367401852336504778468689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7500222739925646970241735612943300944156641 : Int) * (2738653453784477451121 : Int) * (15148117876496346727159261083961730237726899542367401852336504778468689 : Int) = (20540510910850249656168151897372355514789678388895407490645044561 : Int) * 61221756258780599461947597985374219765408028641 * 247430305861631669814129 := rfl
  have hBridge15 : (q11EdgeS003G019082P07LogP2 * (q11EdgeS003G019082P07LogY ^ 2)) = N3.frac (20540510910850249656168151897372355514789678388895407490645044561) (15148117876496346727159261083961730237726899542367401852336504778468689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15148117876496346727159261083961730237726899542367401852336504778468689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15148117876496346727159261083961730237726899542367401852336504778468689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20540510910850249656168151897372355514789678388895407490645044561 : Int) * 15148117876496346727159261083961730237726899542367401852336504778468689 = (20540510910850249656168151897372355514789678388895407490645044561 : Int) * 15148117876496346727159261083961730237726899542367401852336504778468689 := rfl
  have hBridge19 : (q11EdgeS003G019082P07LogP2 * (q11EdgeS003G019082P07LogY ^ 2)) = q11EdgeS003G019082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P07LogY ^ 2) 2 q11EdgeS003G019082P07LogP2 q11EdgeS003G019082P07LogP3 q11EdgeS003G019082P07LogP2_exact hBridge19
theorem q11EdgeS003G019082P07LogP4_exact : (q11EdgeS003G019082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P07LogP4 := by
  have hBridge1 : q11EdgeS003G019082P07LogP4 = N3.frac (56253341148497779030843865855564601493550170720197939301017123543245394342362744402881) (3748103439409541502553572915178297542264626084357401357976910006720889816759463066101876306881) := rfl
  have hBridge2 : q11EdgeS003G019082P07LogP3 = N3.frac (20540510910850249656168151897372355514789678388895407490645044561) (15148117876496346727159261083961730237726899542367401852336504778468689) := rfl
  have hBridge3 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hInt4 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52332145511 : Int) * (-52332145511 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 497423668377 * 497423668377 := rfl
  have hBridge8 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P07LogY ^ 2) = (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) := pow_two q11EdgeS003G019082P07LogY
  have hBridge10 : (q11EdgeS003G019082P07LogY ^ 2) = N3.frac (2738653453784477451121) (247430305861631669814129) := hBridge9.trans hBridge8
  have hInt11 : (15148117876496346727159261083961730237726899542367401852336504778468689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3748103439409541502553572915178297542264626084357401357976910006720889816759463066101876306881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20540510910850249656168151897372355514789678388895407490645044561 : Int) * (2738653453784477451121 : Int) * (3748103439409541502553572915178297542264626084357401357976910006720889816759463066101876306881 : Int) = (56253341148497779030843865855564601493550170720197939301017123543245394342362744402881 : Int) * 15148117876496346727159261083961730237726899542367401852336504778468689 * 247430305861631669814129 := rfl
  have hBridge15 : (q11EdgeS003G019082P07LogP3 * (q11EdgeS003G019082P07LogY ^ 2)) = N3.frac (56253341148497779030843865855564601493550170720197939301017123543245394342362744402881) (3748103439409541502553572915178297542264626084357401357976910006720889816759463066101876306881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3748103439409541502553572915178297542264626084357401357976910006720889816759463066101876306881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3748103439409541502553572915178297542264626084357401357976910006720889816759463066101876306881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (56253341148497779030843865855564601493550170720197939301017123543245394342362744402881 : Int) * 3748103439409541502553572915178297542264626084357401357976910006720889816759463066101876306881 = (56253341148497779030843865855564601493550170720197939301017123543245394342362744402881 : Int) * 3748103439409541502553572915178297542264626084357401357976910006720889816759463066101876306881 := rfl
  have hBridge19 : (q11EdgeS003G019082P07LogP3 * (q11EdgeS003G019082P07LogY ^ 2)) = q11EdgeS003G019082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P07LogY ^ 2) 3 q11EdgeS003G019082P07LogP3 q11EdgeS003G019082P07LogP4 q11EdgeS003G019082P07LogP3_exact hBridge19
theorem q11EdgeS003G019082P07LogP5_exact : (q11EdgeS003G019082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P07LogP5 := by
  have hBridge1 : q11EdgeS003G019082P07LogP5 = N3.frac (154058407023249905986865151181456672672971492785623930958130236099295179482038701307425713560055496009079601) (927394380414136499021512149635358697013996530544767559523801319928820059954293334923054054501621341576886670233721649) := rfl
  have hBridge2 : q11EdgeS003G019082P07LogP4 = N3.frac (56253341148497779030843865855564601493550170720197939301017123543245394342362744402881) (3748103439409541502553572915178297542264626084357401357976910006720889816759463066101876306881) := rfl
  have hBridge3 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hInt4 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52332145511 : Int) * (-52332145511 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 497423668377 * 497423668377 := rfl
  have hBridge8 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P07LogY ^ 2) = (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) := pow_two q11EdgeS003G019082P07LogY
  have hBridge10 : (q11EdgeS003G019082P07LogY ^ 2) = N3.frac (2738653453784477451121) (247430305861631669814129) := hBridge9.trans hBridge8
  have hInt11 : (3748103439409541502553572915178297542264626084357401357976910006720889816759463066101876306881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (927394380414136499021512149635358697013996530544767559523801319928820059954293334923054054501621341576886670233721649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (56253341148497779030843865855564601493550170720197939301017123543245394342362744402881 : Int) * (2738653453784477451121 : Int) * (927394380414136499021512149635358697013996530544767559523801319928820059954293334923054054501621341576886670233721649 : Int) = (154058407023249905986865151181456672672971492785623930958130236099295179482038701307425713560055496009079601 : Int) * 3748103439409541502553572915178297542264626084357401357976910006720889816759463066101876306881 * 247430305861631669814129 := rfl
  have hBridge15 : (q11EdgeS003G019082P07LogP4 * (q11EdgeS003G019082P07LogY ^ 2)) = N3.frac (154058407023249905986865151181456672672971492785623930958130236099295179482038701307425713560055496009079601) (927394380414136499021512149635358697013996530544767559523801319928820059954293334923054054501621341576886670233721649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (927394380414136499021512149635358697013996530544767559523801319928820059954293334923054054501621341576886670233721649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (927394380414136499021512149635358697013996530544767559523801319928820059954293334923054054501621341576886670233721649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (154058407023249905986865151181456672672971492785623930958130236099295179482038701307425713560055496009079601 : Int) * 927394380414136499021512149635358697013996530544767559523801319928820059954293334923054054501621341576886670233721649 = (154058407023249905986865151181456672672971492785623930958130236099295179482038701307425713560055496009079601 : Int) * 927394380414136499021512149635358697013996530544767559523801319928820059954293334923054054501621341576886670233721649 := rfl
  have hBridge19 : (q11EdgeS003G019082P07LogP4 * (q11EdgeS003G019082P07LogY ^ 2)) = q11EdgeS003G019082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P07LogY ^ 2) 4 q11EdgeS003G019082P07LogP4 q11EdgeS003G019082P07LogP5 q11EdgeS003G019082P07LogP4_exact hBridge19
theorem q11EdgeS003G019082P07LogP6_exact : (q11EdgeS003G019082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P07LogP6 := by
  have hBridge1 : q11EdgeS003G019082P07LogP6 = N3.frac (421912588478758152778214270162842198089693570826303857927477670946734485141877064679888982384561281020540550899022406265675682721) (229465475200228188836996955123385355392552271213953741021885348294821370706834120170906592712678721565898283852626603591156317460011753378721) := rfl
  have hBridge2 : q11EdgeS003G019082P07LogP5 = N3.frac (154058407023249905986865151181456672672971492785623930958130236099295179482038701307425713560055496009079601) (927394380414136499021512149635358697013996530544767559523801319928820059954293334923054054501621341576886670233721649) := rfl
  have hBridge3 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hInt4 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-52332145511 : Int) * (-52332145511 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 497423668377 * 497423668377 := rfl
  have hBridge8 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P07LogY ^ 2) = (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) := pow_two q11EdgeS003G019082P07LogY
  have hBridge10 : (q11EdgeS003G019082P07LogY ^ 2) = N3.frac (2738653453784477451121) (247430305861631669814129) := hBridge9.trans hBridge8
  have hInt11 : (927394380414136499021512149635358697013996530544767559523801319928820059954293334923054054501621341576886670233721649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (229465475200228188836996955123385355392552271213953741021885348294821370706834120170906592712678721565898283852626603591156317460011753378721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (154058407023249905986865151181456672672971492785623930958130236099295179482038701307425713560055496009079601 : Int) * (2738653453784477451121 : Int) * (229465475200228188836996955123385355392552271213953741021885348294821370706834120170906592712678721565898283852626603591156317460011753378721 : Int) = (421912588478758152778214270162842198089693570826303857927477670946734485141877064679888982384561281020540550899022406265675682721 : Int) * 927394380414136499021512149635358697013996530544767559523801319928820059954293334923054054501621341576886670233721649 * 247430305861631669814129 := rfl
  have hBridge15 : (q11EdgeS003G019082P07LogP5 * (q11EdgeS003G019082P07LogY ^ 2)) = N3.frac (421912588478758152778214270162842198089693570826303857927477670946734485141877064679888982384561281020540550899022406265675682721) (229465475200228188836996955123385355392552271213953741021885348294821370706834120170906592712678721565898283852626603591156317460011753378721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229465475200228188836996955123385355392552271213953741021885348294821370706834120170906592712678721565898283852626603591156317460011753378721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229465475200228188836996955123385355392552271213953741021885348294821370706834120170906592712678721565898283852626603591156317460011753378721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (421912588478758152778214270162842198089693570826303857927477670946734485141877064679888982384561281020540550899022406265675682721 : Int) * 229465475200228188836996955123385355392552271213953741021885348294821370706834120170906592712678721565898283852626603591156317460011753378721 = (421912588478758152778214270162842198089693570826303857927477670946734485141877064679888982384561281020540550899022406265675682721 : Int) * 229465475200228188836996955123385355392552271213953741021885348294821370706834120170906592712678721565898283852626603591156317460011753378721 := rfl
  have hBridge19 : (q11EdgeS003G019082P07LogP5 * (q11EdgeS003G019082P07LogY ^ 2)) = q11EdgeS003G019082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P07LogY ^ 2) 5 q11EdgeS003G019082P07LogP5 q11EdgeS003G019082P07LogP6 q11EdgeS003G019082P07LogP5_exact hBridge19
def q11EdgeS003G019082P07LogPositive : QI := ⟨((529912824241 : Rat) / 1099511627776), ((132478206061 : Rat) / 274877906944)⟩
theorem q11EdgeS003G019082P07LogPositive_exact : logPos q11EdgeS003G019082P07LogArgument q11EdgeS003G019082P07LogK = q11EdgeS003G019082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G019082P07LogArgument q11EdgeS003G019082P07LogK q11EdgeS003G019082P07LogDown q11EdgeS003G019082P07LogUp q11EdgeS003G019082P07LogY q11EdgeS003G019082P07LogH0 q11EdgeS003G019082P07LogP6 q11EdgeS003G019082P07LogPositive
    q11EdgeS003G019082P07LogDown_exact q11EdgeS003G019082P07LogUp_exact q11EdgeS003G019082P07LogY_exact q11EdgeS003G019082P07LogH0_exact q11EdgeS003G019082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P07LogDown = N3.frac (222545761433) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G019082P07LogUp = N3.frac (890183045733) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G019082P07LogY = N3.frac (-52332145511) (497423668377) := rfl
  have hBridge7 : q11EdgeS003G019082P07LogH0 = N3.frac (119457654976838720323233172806328325180568729872422455090446134813009441949186463317356725608476166111068023991177271236) (119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955) := rfl
  have hBridge8 : q11EdgeS003G019082P07LogP6 = N3.frac (421912588478758152778214270162842198089693570826303857927477670946734485141877064679888982384561281020540550899022406265675682721) (229465475200228188836996955123385355392552271213953741021885348294821370706834120170906592712678721565898283852626603591156317460011753378721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (222545761433 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 222545761432 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G019082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (497423668377 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 497423668376 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-52332145511 : Int) * 1 < (0 : Int) * 497423668377 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52332145510 rfl
  have hBridge16 : q11EdgeS003G019082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G019082P07LogY) = N3.frac (52332145511) (497423668377) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-52332145511) (497423668377))
  have hInt18 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59201182391352901619218017045359533467039738893264889575743085994680894745943240419712151211702338205075446720481149375553371188035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-52332145511 : Int) * (119457654976838720323233172806328325180568729872422455090446134813009441949186463317356725608476166111068023991177271236 : Int) * (59201182391352901619218017045359533467039738893264889575743085994680894745943240419712151211702338205075446720481149375553371188035 : Int) = (-6251475382650757246734471353282982134990448121420064385857089792941932891901733466395375936437274739899818819125527938518266821596 : Int) * 497423668377 * 119015612153147517374427392536537699450129554753245170138887836057531907694134311315125270327708072169033789346660944955 := rfl
  have hBridge22 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogH0) = N3.frac (-6251475382650757246734471353282982134990448121420064385857089792941932891901733466395375936437274739899818819125527938518266821596) (59201182391352901619218017045359533467039738893264889575743085994680894745943240419712151211702338205075446720481149375553371188035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (59201182391352901619218017045359533467039738893264889575743085994680894745943240419712151211702338205075446720481149375553371188035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59201182391352901619218017045359533467039738893264889575743085994680894745943240419712151211702338205075446720481149375553371188035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-6251475382650757246734471353282982134990448121420064385857089792941932891901733466395375936437274739899818819125527938518266821596 : Int) * (59201182391352901619218017045359533467039738893264889575743085994680894745943240419712151211702338205075446720481149375553371188035 : Int) = (-12502950765301514493468942706565964269980896242840128771714179585883865783803466932790751872874549479799637638251055877036533643192 : Int) * 1 * 59201182391352901619218017045359533467039738893264889575743085994680894745943240419712151211702338205075446720481149375553371188035 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogH0)) = N3.frac (-12502950765301514493468942706565964269980896242840128771714179585883865783803466932790751872874549479799637638251055877036533643192) (59201182391352901619218017045359533467039738893264889575743085994680894745943240419712151211702338205075446720481149375553371188035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (229465475200228188836996955123385355392552271213953741021885348294821370706834120170906592712678721565898283852626603591156317460011753378721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (114141558439969024278781706713853588138363209611967888889088838589518367928928837479441607536954505239539706099222349605135177346197421371179223992405817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52332145511 : Int) * (421912588478758152778214270162842198089693570826303857927477670946734485141877064679888982384561281020540550899022406265675682721 : Int) * (114141558439969024278781706713853588138363209611967888889088838589518367928928837479441607536954505239539706099222349605135177346197421371179223992405817 : Int) = (22079590973193033783767078096898523575760930177883317999361432361187886206726378028501508861474576718263490689523742432344697952889640415431 : Int) * 497423668377 * 229465475200228188836996955123385355392552271213953741021885348294821370706834120170906592712678721565898283852626603591156317460011753378721 := rfl
  have hBridge32 : ((-q11EdgeS003G019082P07LogY) * q11EdgeS003G019082P07LogP6) = N3.frac (22079590973193033783767078096898523575760930177883317999361432361187886206726378028501508861474576718263490689523742432344697952889640415431) (114141558439969024278781706713853588138363209611967888889088838589518367928928837479441607536954505239539706099222349605135177346197421371179223992405817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (497423668377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-52332145511 : Int) * (-52332145511 : Int) * (247430305861631669814129 : Int) = (2738653453784477451121 : Int) * 497423668377 * 497423668377 := rfl
  have hBridge37 : (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) = N3.frac (2738653453784477451121) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G019082P07LogY ^ 2) = (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogY) := pow_two q11EdgeS003G019082P07LogY
  have hBridge39 : (q11EdgeS003G019082P07LogY ^ 2) = N3.frac (2738653453784477451121) (247430305861631669814129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 247430305861631669814129 - (2738653453784477451121 : Int) * 1) * (247430305861631669814129 : Int) = (244691652407847192363008 : Int) * 1 * 247430305861631669814129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G019082P07LogY ^ 2)) = N3.frac (244691652407847192363008) (247430305861631669814129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (114141558439969024278781706713853588138363209611967888889088838589518367928928837479441607536954505239539706099222349605135177346197421371179223992405817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (247430305861631669814129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (112878195926014192481170600230886276182439149709135270821199397154075750542956736224442851020476205240885900829905180434842568065168081102711612332048384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (244691652407847192363008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (22079590973193033783767078096898523575760930177883317999361432361187886206726378028501508861474576718263490689523742432344697952889640415431 : Int) * 247430305861631669814129 * (112878195926014192481170600230886276182439149709135270821199397154075750542956736224442851020476205240885900829905180434842568065168081102711612332048384 : Int) = (22079590973193033783767078096898523575760930177883317999361432361187886206726378028501508861474576718263490689523742432344697952889640415431 : Int) * 114141558439969024278781706713853588138363209611967888889088838589518367928928837479441607536954505239539706099222349605135177346197421371179223992405817 * (244691652407847192363008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G019082P07LogY) * q11EdgeS003G019082P07LogP6) / ((1 : Rat) - (q11EdgeS003G019082P07LogY ^ 2))) = N3.frac (22079590973193033783767078096898523575760930177883317999361432361187886206726378028501508861474576718263490689523742432344697952889640415431) (112878195926014192481170600230886276182439149709135270821199397154075750542956736224442851020476205240885900829905180434842568065168081102711612332048384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (112878195926014192481170600230886276182439149709135270821199397154075750542956736224442851020476205240885900829905180434842568065168081102711612332048384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (56439097963007096240585300115443138091219574854567635410599698577037875271478368112221425510238102620442950414952590217421284032584040551355806166024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (22079590973193033783767078096898523575760930177883317999361432361187886206726378028501508861474576718263490689523742432344697952889640415431 : Int) * (56439097963007096240585300115443138091219574854567635410599698577037875271478368112221425510238102620442950414952590217421284032584040551355806166024192 : Int) = (22079590973193033783767078096898523575760930177883317999361432361187886206726378028501508861474576718263490689523742432344697952889640415431 : Int) * 1 * 112878195926014192481170600230886276182439149709135270821199397154075750542956736224442851020476205240885900829905180434842568065168081102711612332048384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G019082P07LogY) * q11EdgeS003G019082P07LogP6) / ((1 : Rat) - (q11EdgeS003G019082P07LogY ^ 2)))) = N3.frac (22079590973193033783767078096898523575760930177883317999361432361187886206726378028501508861474576718263490689523742432344697952889640415431) (56439097963007096240585300115443138091219574854567635410599698577037875271478368112221425510238102620442950414952590217421284032584040551355806166024192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G019082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G019082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G019082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G019082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((890183045733 : Int) * 274877906944 - (222545761433 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G019082P07LogUp - q11EdgeS003G019082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (890183045732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (222545761433 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (890183045732 : Int) = (1 : Int) * 1099511627776 * (222545761433 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G019082P07LogUp - q11EdgeS003G019082P07LogDown) / q11EdgeS003G019082P07LogDown) = N3.frac (1) (890183045732) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (59201182391352901619218017045359533467039738893264889575743085994680894745943240419712151211702338205075446720481149375553371188035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (56439097963007096240585300115443138091219574854567635410599698577037875271478368112221425510238102620442950414952590217421284032584040551355806166024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-12502950765301514493468942706565964269980896242840128771714179585883865783803466932790751872874549479799637638251055877036533643192 : Int) * 56439097963007096240585300115443138091219574854567635410599698577037875271478368112221425510238102620442950414952590217421284032584040551355806166024192 - (22079590973193033783767078096898523575760930177883317999361432361187886206726378028501508861474576718263490689523742432344697952889640415431 : Int) * 59201182391352901619218017045359533467039738893264889575743085994680894745943240419712151211702338205075446720481149375553371188035) * (21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920 : Int) = (-4589051524111878480609684826729990084349678863192088355688078001146072603410092688569982852960359031252235500298756410272001748501826487888860193977703239 : Int) * 59201182391352901619218017045359533467039738893264889575743085994680894745943240419712151211702338205075446720481149375553371188035 * 56439097963007096240585300115443138091219574854567635410599698577037875271478368112221425510238102620442950414952590217421284032584040551355806166024192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P07LogY) * q11EdgeS003G019082P07LogP6) / ((1 : Rat) - (q11EdgeS003G019082P07LogY ^ 2))))) = N3.frac (-4589051524111878480609684826729990084349678863192088355688078001146072603410092688569982852960359031252235500298756410272001748501826487888860193977703239) (21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G019082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2072243949485562520277532629437027756225541717434743846233452220169027517272870228119397050995032263648084250426935885782927928213582574107359444992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4589051524111878480609684826729990084349678863192088355688078001146072603410092688569982852960359031252235500298756410272001748501826487888860193977703239 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920) * (2072243949485562520277532629437027756225541717434743846233452220169027517272870228119397050995032263648084250426935885782927928213582574107359444992000000000000000000000 : Int) = (998723993497277851212162875557863494589089718244634788307092415400636650967817869585868444085500512469672362117713363354520071187801337907726671041578348612107684605289 : Int) * 21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P07LogY) * q11EdgeS003G019082P07LogP6) / ((1 : Rat) - (q11EdgeS003G019082P07LogY ^ 2))))) + ((q11EdgeS003G019082P07LogK : Rat) * L2.lo)) = N3.frac (998723993497277851212162875557863494589089718244634788307092415400636650967817869585868444085500512469672362117713363354520071187801337907726671041578348612107684605289) (2072243949485562520277532629437027756225541717434743846233452220169027517272870228119397050995032263648084250426935885782927928213582574107359444992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (59201182391352901619218017045359533467039738893264889575743085994680894745943240419712151211702338205075446720481149375553371188035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (56439097963007096240585300115443138091219574854567635410599698577037875271478368112221425510238102620442950414952590217421284032584040551355806166024192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-12502950765301514493468942706565964269980896242840128771714179585883865783803466932790751872874549479799637638251055877036533643192 : Int) * 56439097963007096240585300115443138091219574854567635410599698577037875271478368112221425510238102620442950414952590217421284032584040551355806166024192 + (22079590973193033783767078096898523575760930177883317999361432361187886206726378028501508861474576718263490689523742432344697952889640415431 : Int) * 59201182391352901619218017045359533467039738893264889575743085994680894745943240419712151211702338205075446720481149375553371188035) * (21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920 : Int) = (-4589051524094877195560326190716489434215067000038752439451107846286564300491978016190803541878412869428900076225693522441068466828921070465135170857821369 : Int) * 59201182391352901619218017045359533467039738893264889575743085994680894745943240419712151211702338205075446720481149375553371188035 * 56439097963007096240585300115443138091219574854567635410599698577037875271478368112221425510238102620442950414952590217421284032584040551355806166024192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P07LogY) * q11EdgeS003G019082P07LogP6) / ((1 : Rat) - (q11EdgeS003G019082P07LogY ^ 2))))) = N3.frac (-4589051524094877195560326190716489434215067000038752439451107846286564300491978016190803541878412869428900076225693522441068466828921070465135170857821369) (21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (890183045732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4589051524094877195560326190716489434215067000038752439451107846286564300491978016190803541878412869428900076225693522441068466828921070465135170857821369 : Int) * 890183045732 + (1 : Int) * 21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920) * (21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920 : Int) = (-4589051524070467549903808579294161738697903184537688134893128460488848985044432089193378475036019685122845517978250605492870995793481785554239907673498809 : Int) * 21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920 * 890183045732 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P07LogY) * q11EdgeS003G019082P07LogP6) / ((1 : Rat) - (q11EdgeS003G019082P07LogY ^ 2))))) + ((q11EdgeS003G019082P07LogUp - q11EdgeS003G019082P07LogDown) / q11EdgeS003G019082P07LogDown)) = N3.frac (-4589051524070467549903808579294161738697903184537688134893128460488848985044432089193378475036019685122845517978250605492870995793481785554239907673498809) (21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G019082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2072243949485562520277532629437027756225541717434743846233452220169027517272870228119397050995032263648084250426935885782927928213582574107359444992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4589051524070467549903808579294161738697903184537688134893128460488848985044432089193378475036019685122845517978250605492870995793481785554239907673498809 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920) * (2072243949485562520277532629437027756225541717434743846233452220169027517272870228119397050995032263648084250426935885782927928213582574107359444992000000000000000000000 : Int) = (998723993501227105317502431312676314804734651868792296104340214031945412373642672302005754104407918118151368993890910264615408923750038771405362968224513087765337019031 : Int) * 21729052715757732052625340544445608165119536319008539633080883952159581979519171723205248821441669508870535909756747233707194352544855612271985373919313920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P07LogY) * q11EdgeS003G019082P07LogP6) / ((1 : Rat) - (q11EdgeS003G019082P07LogY ^ 2))))) + ((q11EdgeS003G019082P07LogUp - q11EdgeS003G019082P07LogDown) / q11EdgeS003G019082P07LogDown)) + ((q11EdgeS003G019082P07LogK : Rat) * L2.hi)) = N3.frac (998723993501227105317502431312676314804734651868792296104340214031945412373642672302005754104407918118151368993890910264615408923750038771405362968224513087765337019031) (2072243949485562520277532629437027756225541717434743846233452220169027517272870228119397050995032263648084250426935885782927928213582574107359444992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2072243949485562520277532629437027756225541717434743846233452220169027517272870228119397050995032263648084250426935885782927928213582574107359444992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (529912824241 : Int) * 2072243949485562520277532629437027756225541717434743846233452220169027517272870228119397050995032263648084250426935885782927928213582574107359444992000000000000000000000 ≤ (998723993497277851212162875557863494589089718244634788307092415400636650967817869585868444085500512469672362117713363354520071187801337907726671041578348612107684605289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 920635036391591230257142850273722691252900294204656821716461219839518748023070516216862094540001832596833409851773337148399135541643125958487807664510722559724448907264 rfl
  have hInt115 : (998723993497277851212162875557863494589089718244634788307092415400636650967817869585868444085500512469672362117713363354520071187801337907726671041578348612107684605289 : Int) * 1099511627776 < ((529912824241 : Int)+1) * 2072243949485562520277532629437027756225541717434743846233452220169027517272870228119397050995032263648084250426935885782927928213582574107359444992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1151608913093971290020389779163305064972641423230087024516991000329508769249799711902534956455030431051250840575162548634528792671939448148871637327489277440275551092735 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P07LogY) * q11EdgeS003G019082P07LogP6) / ((1 : Rat) - (q11EdgeS003G019082P07LogY ^ 2))))) + ((q11EdgeS003G019082P07LogK : Rat) * L2.lo))) = N3.frac (529912824241) 1099511627776 := root129_rdn_cert (529912824241 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2072243949485562520277532629437027756225541717434743846233452220169027517272870228119397050995032263648084250426935885782927928213582574107359444992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((529912824244 : Int)-1) * 2072243949485562520277532629437027756225541717434743846233452220169027517272870228119397050995032263648084250426935885782927928213582574107359444992000000000000000000000 < (998723993501227105317502431312676314804734651868792296104340214031945412373642672302005754104407918118151368993890910264615408923750038771405362968224513087765337019031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1118397947283411710877029892896667489546713254098508375192517910070298675771529861992902914130227014290536388899425486983977837370333613456922808697881656104006300205055 rfl
  have hInt119 : (998723993501227105317502431312676314804734651868792296104340214031945412373642672302005754104407918118151368993890910264615408923750038771405362968224513087765337019031 : Int) * 1099511627776 ≤ (529912824244 : Int) * 2072243949485562520277532629437027756225541717434743846233452220169027517272870228119397050995032263648084250426935885782927928213582574107359444992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953846002202150809400502736540360266678828463336235471040934310098728841501340366126494136864805249357547861527510398798950090843248960650436636294118343895993699794944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P07LogY) * q11EdgeS003G019082P07LogP6) / ((1 : Rat) - (q11EdgeS003G019082P07LogY ^ 2))))) + ((q11EdgeS003G019082P07LogUp - q11EdgeS003G019082P07LogDown) / q11EdgeS003G019082P07LogDown)) + ((q11EdgeS003G019082P07LogK : Rat) * L2.hi))) = N3.frac (529912824244) 1099511627776 := root129_rup_cert (529912824244 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G019082P07LogPositive.lo = N3.frac (529912824241) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G019082P07LogPositive.hi = N3.frac (132478206061) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (529912824241 : Int) * 1099511627776 = (529912824241 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS003G019082P07LogY) * q11EdgeS003G019082P07LogP6) / ((1 : Rat) - (q11EdgeS003G019082P07LogY ^ 2))))) + ((q11EdgeS003G019082P07LogK : Rat) * L2.lo))) = q11EdgeS003G019082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (529912824244 : Int) * 274877906944 = (132478206061 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G019082P07LogY * q11EdgeS003G019082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS003G019082P07LogY) * q11EdgeS003G019082P07LogP6) / ((1 : Rat) - (q11EdgeS003G019082P07LogY ^ 2))))) + ((q11EdgeS003G019082P07LogUp - q11EdgeS003G019082P07LogDown) / q11EdgeS003G019082P07LogDown)) + ((q11EdgeS003G019082P07LogK : Rat) * L2.hi))) = q11EdgeS003G019082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G019082P07LogValue : QI := ⟨((529912824241 : Rat) / 1099511627776), ((132478206061 : Rat) / 274877906944)⟩
theorem q11EdgeS003G019082P07LogValue_exact : logI q11EdgeS003G019082P07LogArgument = q11EdgeS003G019082P07LogValue := by
  refine q11LogI082_exact q11EdgeS003G019082P07LogArgument q11EdgeS003G019082P07LogK q11EdgeS003G019082P07LogPositive q11EdgeS003G019082P07LogValue q11EdgeS003G019082P07LogK_exact q11EdgeS003G019082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P07LogArgument = N3.frac (40969981149136332326198123707132652277049) (25302083026172432873430545831010844140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25302083026172432873430545831010844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25302083026172432873430545831010844140624 rfl
  have hInt7 : (0 : Int) * 25302083026172432873430545831010844140625 < (40969981149136332326198123707132652277049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40969981149136332326198123707132652277048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G019082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P07LogPositive.lo = N3.frac (529912824241) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G019082P07LogPositive.hi = N3.frac (132478206061) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G019082P07LogValue.lo = N3.frac (529912824241) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G019082P07LogValue.hi = N3.frac (132478206061) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (529912824241 : Int) * 1099511627776 = (529912824241 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G019082P07LogPositive.lo = q11EdgeS003G019082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (132478206061 : Int) * 274877906944 = (132478206061 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G019082P07LogPositive.hi = q11EdgeS003G019082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G019082P07AtanMagnitude : Rat := ((196627423358094430507 : Rat) / 48037876021875000000)
def q11EdgeS003G019082P07AtanReduced : Rat := ((48037876021875000000 : Rat) / 196627423358094430507)
def q11EdgeS003G019082P07AtanRatio : Rat := ((-4475919270594430507 : Rat) / 834547569454252722028)
def q11EdgeS003G019082P07AtanDown : Rat := ((-5896997923 : Rat) / 1099511627776)
def q11EdgeS003G019082P07AtanUp : Rat := ((-2948498961 : Rat) / 549755813888)
def q11EdgeS003G019082P07AtanIndex : Nat := 1
theorem q11EdgeS003G019082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G019082P07AtanArgument = q11EdgeS003G019082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS003G019082P07AtanArgument = N3.frac (196627423358094430507) (48037876021875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48037876021875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48037876021874999999 rfl
  have hInt5 : (0 : Int) * 48037876021875000000 ≤ (196627423358094430507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196627423358094430507 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G019082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G019082P07AtanMagnitude = N3.frac (196627423358094430507) (48037876021875000000) := rfl
  have hInt8 : (48037876021875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (48037876021875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (196627423358094430507 : Int) * 48037876021875000000 = (196627423358094430507 : Int) * 48037876021875000000 := rfl
  have hBridge11 : q11EdgeS003G019082P07AtanArgument = q11EdgeS003G019082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G019082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS003G019082P07AtanMagnitude = q11EdgeS003G019082P07AtanReduced := by
  have hBridge1 : q11EdgeS003G019082P07AtanMagnitude = N3.frac (196627423358094430507) (48037876021875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (48037876021875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48037876021874999999 rfl
  have hInt5 : (1 : Int) * 48037876021875000000 < (196627423358094430507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148589547336219430506 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G019082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (48037876021875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (196627423358094430507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (196627423358094430507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 48037876021875000000 * (196627423358094430507 : Int) = (48037876021875000000 : Int) * 1 * (196627423358094430507 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G019082P07AtanMagnitude) = N3.frac (48037876021875000000) (196627423358094430507) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G019082P07AtanReduced = N3.frac (48037876021875000000) (196627423358094430507) := rfl
  have hInt14 : (196627423358094430507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (196627423358094430507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (48037876021875000000 : Int) * 196627423358094430507 = (48037876021875000000 : Int) * 196627423358094430507 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G019082P07AtanMagnitude) = q11EdgeS003G019082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G019082P07AtanIndex_exact : atIdx q11EdgeS003G019082P07AtanReduced = q11EdgeS003G019082P07AtanIndex := by
  have hBridge1 : q11EdgeS003G019082P07AtanReduced = N3.frac (48037876021875000000) (196627423358094430507) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (196627423358094430507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196627423358094430506 rfl
  have hInt12 : (1 : Int) * 196627423358094430507 ≤ (48037876021875000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 187675584816905569493 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G019082P07AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (196627423358094430507 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 196627423358094430506 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (48037876021875000000 : Int) * 8 < (3 : Int) * 196627423358094430507 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205579261899283291520 rfl
  have hBridge25 : q11EdgeS003G019082P07AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G019082P07AtanIndex]
theorem q11EdgeS003G019082P07AtanRatio_exact : (q11EdgeS003G019082P07AtanReduced - (q11EdgeS003G019082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS003G019082P07AtanReduced * ((q11EdgeS003G019082P07AtanIndex : Rat) / 4)) = q11EdgeS003G019082P07AtanRatio := by
  have hBridge1 : q11EdgeS003G019082P07AtanReduced = N3.frac (48037876021875000000) (196627423358094430507) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G019082P07AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G019082P07AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G019082P07AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G019082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (196627423358094430507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (786509693432377722028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((48037876021875000000 : Int) * 4 - (1 : Int) * 196627423358094430507) * (786509693432377722028 : Int) = (-4475919270594430507 : Int) * 196627423358094430507 * 4 := rfl
  have hBridge16 : (q11EdgeS003G019082P07AtanReduced - ((q11EdgeS003G019082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (-4475919270594430507) (786509693432377722028) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (196627423358094430507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (196627423358094430507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48037876021875000000 : Int) * (1 : Int) * (196627423358094430507 : Int) = (12009469005468750000 : Int) * 196627423358094430507 * 4 := rfl
  have hBridge22 : (q11EdgeS003G019082P07AtanReduced * ((q11EdgeS003G019082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (12009469005468750000) (196627423358094430507) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (196627423358094430507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (196627423358094430507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 196627423358094430507 + (12009469005468750000 : Int) * 1) * (196627423358094430507 : Int) = (208636892363563180507 : Int) * 1 * 196627423358094430507 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G019082P07AtanReduced * ((q11EdgeS003G019082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (208636892363563180507) (196627423358094430507) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (786509693432377722028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (196627423358094430507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (834547569454252722028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (208636892363563180507 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-4475919270594430507 : Int) * 196627423358094430507 * (834547569454252722028 : Int) = (-4475919270594430507 : Int) * 786509693432377722028 * (208636892363563180507 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G019082P07AtanReduced - ((q11EdgeS003G019082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P07AtanReduced * ((q11EdgeS003G019082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-4475919270594430507) (834547569454252722028) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G019082P07AtanRatio = N3.frac (-4475919270594430507) (834547569454252722028) := rfl
  have hInt35 : (834547569454252722028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (834547569454252722028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-4475919270594430507 : Int) * 834547569454252722028 = (-4475919270594430507 : Int) * 834547569454252722028 := rfl
  have hBridge38 : ((q11EdgeS003G019082P07AtanReduced - ((q11EdgeS003G019082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G019082P07AtanReduced * ((q11EdgeS003G019082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G019082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G019082P07AtanDown_exact : rdn q11EdgeS003G019082P07AtanRatio = q11EdgeS003G019082P07AtanDown := by
  have hBridge1 : q11EdgeS003G019082P07AtanRatio = N3.frac (-4475919270594430507) (834547569454252722028) := rfl
  have hInt2 : 0 < (834547569454252722028 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-5896997923 : Int) * 834547569454252722028 ≤ (-4475919270594430507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 711177647444929385412 rfl
  have hInt4 : (-4475919270594430507 : Int) * 1099511627776 < ((-5896997923 : Int)+1) * 834547569454252722028 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123369922009323336615 rfl
  have hBridge5 : (rdn q11EdgeS003G019082P07AtanRatio) = N3.frac (-5896997923) 1099511627776 := root129_rdn_cert (-5896997923 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-5896997923 : Int) * 1099511627776 = (-5896997923 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G019082P07AtanRatio) = q11EdgeS003G019082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G019082P07AtanUp_exact : rup q11EdgeS003G019082P07AtanRatio = q11EdgeS003G019082P07AtanUp := by
  have hBridge1 : q11EdgeS003G019082P07AtanRatio = N3.frac (-4475919270594430507) (834547569454252722028) := rfl
  have hInt2 : 0 < (834547569454252722028 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-5896997922 : Int)-1) * 834547569454252722028 < (-4475919270594430507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 711177647444929385411 rfl
  have hInt4 : (-4475919270594430507 : Int) * 1099511627776 ≤ (-5896997922 : Int) * 834547569454252722028 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 123369922009323336616 rfl
  have hBridge5 : (rup q11EdgeS003G019082P07AtanRatio) = N3.frac (-5896997922) 1099511627776 := root129_rup_cert (-5896997922 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G019082P07AtanUp = N3.frac (-2948498961) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-5896997922 : Int) * 549755813888 = (-2948498961 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G019082P07AtanRatio) = q11EdgeS003G019082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G019082P07AtanH0 : Rat := ((8947410037890530232930424459644320687767286996767329481930698102334251719537208274447933443029882539555687695092337927656653 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G019082P07AtanH1 : Rat := ((2467022448492287350829739762436938753146577456434584359680204228037106570002019329008801382089048603 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G019082P07AtanH2 : Rat := ((1224399859013712220795559387134584593712161809935974119442654741741878436413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G019082P07AtanH3 : Rat := ((144685425100176879432393389553636078126752988364399 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G019082P07AtanH4 : Rat := ((13297871044500386124942575 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G019082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G019082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G019082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G019082P07AtanP1 : Rat := ((34774584503866313929 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G019082P07AtanP2 : Rat := ((1209271727416539170870023384397579417041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G019082P07AtanP3 : Rat := ((42051921873182832218636023279018489493005077038489318264089 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G019082P07AtanP4 : Rat := ((1462338110728980614215787422030777970121704649779302227743585566342661401195681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G019082P07AtanP5 : Rat := ((50852200204769151174327803034159924444236291960381144182373343588788989966321595331918018704940649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G019082P07AtanP6 : Rat := ((1768364133228272720476932038725560971182651451435283109950357581077143358849140191193219113452835180140335072346999921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G019082P07AtanH6_exact : hsum (-q11EdgeS003G019082P07AtanDown ^ 2) 6 0 = q11EdgeS003G019082P07AtanH6 := by
  have hBridge1 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5896997923 : Int) * (-5896997923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34774584503866313929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07AtanDown ^ 2) = (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) := pow_two q11EdgeS003G019082P07AtanDown
  have hBridge8 : (q11EdgeS003G019082P07AtanDown ^ 2) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P07AtanDown ^ 2)) = N3.frac (-34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G019082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G019082P07AtanH5_exact : hsum (-q11EdgeS003G019082P07AtanDown ^ 2) 5 1 = q11EdgeS003G019082P07AtanH5 := by
  have hBridge1 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5896997923 : Int) * (-5896997923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34774584503866313929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07AtanDown ^ 2) = (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) := pow_two q11EdgeS003G019082P07AtanDown
  have hBridge8 : (q11EdgeS003G019082P07AtanDown ^ 2) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P07AtanDown ^ 2)) = N3.frac (-34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-34774584503866313929 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH6)) = q11EdgeS003G019082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P07AtanDown ^ 2) 5 0 q11EdgeS003G019082P07AtanH6 q11EdgeS003G019082P07AtanH5 q11EdgeS003G019082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_91e0333a1e9ae767 : q11EdgeS003G019082P07AtanH4 = N3.frac (13297871044500386124942575) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P07AtanH4_exact : hsum (-q11EdgeS003G019082P07AtanDown ^ 2) 4 2 = q11EdgeS003G019082P07AtanH4 := by
  have hBridge1 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5896997923 : Int) * (-5896997923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34774584503866313929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07AtanDown ^ 2) = (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) := pow_two q11EdgeS003G019082P07AtanDown
  have hBridge8 : (q11EdgeS003G019082P07AtanDown ^ 2) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P07AtanDown ^ 2)) = N3.frac (-34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P07AtanH4 = N3.frac (13297871044500386124942575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91e0333a1e9ae767
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-34774584503866313929 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-34774584503866313929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH5) = N3.frac (-34774584503866313929) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-34774584503866313929 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13297871044500386124942575 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH5)) = N3.frac (13297871044500386124942575) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13297871044500386124942575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13297871044500386124942575 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH5)) = q11EdgeS003G019082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P07AtanDown ^ 2) 4 1 q11EdgeS003G019082P07AtanH5 q11EdgeS003G019082P07AtanH4 q11EdgeS003G019082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3574d161f833247a : q11EdgeS003G019082P07AtanH3 = N3.frac (144685425100176879432393389553636078126752988364399) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P07AtanH3_exact : hsum (-q11EdgeS003G019082P07AtanDown ^ 2) 3 3 = q11EdgeS003G019082P07AtanH3 := by
  have hBridge1 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5896997923 : Int) * (-5896997923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34774584503866313929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07AtanDown ^ 2) = (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) := pow_two q11EdgeS003G019082P07AtanDown
  have hBridge8 : (q11EdgeS003G019082P07AtanDown ^ 2) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P07AtanDown ^ 2)) = N3.frac (-34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P07AtanH3 = N3.frac (144685425100176879432393389553636078126752988364399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3574d161f833247a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P07AtanH4 = N3.frac (13297871044500386124942575) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_91e0333a1e9ae767
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-34774584503866313929 : Int) * (13297871044500386124942575 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-462427940358495681629840753705831312047627175 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH4) = N3.frac (-462427940358495681629840753705831312047627175) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-462427940358495681629840753705831312047627175 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144685425100176879432393389553636078126752988364399 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH4)) = N3.frac (144685425100176879432393389553636078126752988364399) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144685425100176879432393389553636078126752988364399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144685425100176879432393389553636078126752988364399 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH4)) = q11EdgeS003G019082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P07AtanDown ^ 2) 3 2 q11EdgeS003G019082P07AtanH4 q11EdgeS003G019082P07AtanH3 q11EdgeS003G019082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_09cc86d1ccf8b6ce : q11EdgeS003G019082P07AtanH2 = N3.frac (1224399859013712220795559387134584593712161809935974119442654741741878436413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P07AtanH2_exact : hsum (-q11EdgeS003G019082P07AtanDown ^ 2) 2 4 = q11EdgeS003G019082P07AtanH2 := by
  have hBridge1 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5896997923 : Int) * (-5896997923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34774584503866313929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07AtanDown ^ 2) = (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) := pow_two q11EdgeS003G019082P07AtanDown
  have hBridge8 : (q11EdgeS003G019082P07AtanDown ^ 2) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P07AtanDown ^ 2)) = N3.frac (-34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P07AtanH2 = N3.frac (1224399859013712220795559387134584593712161809935974119442654741741878436413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09cc86d1ccf8b6ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P07AtanH3 = N3.frac (144685425100176879432393389553636078126752988364399) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3574d161f833247a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-34774584503866313929 : Int) * (144685425100176879432393389553636078126752988364399 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-5031375541623921133156176051587551256906119765963707123671150781413671 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH3) = N3.frac (-5031375541623921133156176051587551256906119765963707123671150781413671) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-5031375541623921133156176051587551256906119765963707123671150781413671 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224399859013712220795559387134584593712161809935974119442654741741878436413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH3)) = N3.frac (1224399859013712220795559387134584593712161809935974119442654741741878436413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224399859013712220795559387134584593712161809935974119442654741741878436413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224399859013712220795559387134584593712161809935974119442654741741878436413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH3)) = q11EdgeS003G019082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P07AtanDown ^ 2) 2 3 q11EdgeS003G019082P07AtanH3 q11EdgeS003G019082P07AtanH2 q11EdgeS003G019082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_45f50c6af16d2899 : q11EdgeS003G019082P07AtanH1 = N3.frac (2467022448492287350829739762436938753146577456434584359680204228037106570002019329008801382089048603) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P07AtanH1_exact : hsum (-q11EdgeS003G019082P07AtanDown ^ 2) 1 5 = q11EdgeS003G019082P07AtanH1 := by
  have hBridge1 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5896997923 : Int) * (-5896997923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34774584503866313929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07AtanDown ^ 2) = (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) := pow_two q11EdgeS003G019082P07AtanDown
  have hBridge8 : (q11EdgeS003G019082P07AtanDown ^ 2) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P07AtanDown ^ 2)) = N3.frac (-34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P07AtanH1 = N3.frac (2467022448492287350829739762436938753146577456434584359680204228037106570002019329008801382089048603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45f50c6af16d2899
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P07AtanH2 = N3.frac (1224399859013712220795559387134584593712161809935974119442654741741878436413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_09cc86d1ccf8b6ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-34774584503866313929 : Int) * (1224399859013712220795559387134584593712161809935974119442654741741878436413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-42577996363794336510308188893939219546266887349589608628828997557213274620506267719828322696677 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH2) = N3.frac (-42577996363794336510308188893939219546266887349589608628828997557213274620506267719828322696677) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-42577996363794336510308188893939219546266887349589608628828997557213274620506267719828322696677 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2467022448492287350829739762436938753146577456434584359680204228037106570002019329008801382089048603 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH2)) = N3.frac (2467022448492287350829739762436938753146577456434584359680204228037106570002019329008801382089048603) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2467022448492287350829739762436938753146577456434584359680204228037106570002019329008801382089048603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2467022448492287350829739762436938753146577456434584359680204228037106570002019329008801382089048603 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH2)) = q11EdgeS003G019082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P07AtanDown ^ 2) 1 4 q11EdgeS003G019082P07AtanH2 q11EdgeS003G019082P07AtanH1 q11EdgeS003G019082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_a4081a8beb950ece : q11EdgeS003G019082P07AtanH0 = N3.frac (8947410037890530232930424459644320687767286996767329481930698102334251719537208274447933443029882539555687695092337927656653) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P07AtanH0_exact : hsum (-q11EdgeS003G019082P07AtanDown ^ 2) 0 6 = q11EdgeS003G019082P07AtanH0 := by
  have hBridge1 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-5896997923 : Int) * (-5896997923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34774584503866313929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G019082P07AtanDown ^ 2) = (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) := pow_two q11EdgeS003G019082P07AtanDown
  have hBridge8 : (q11EdgeS003G019082P07AtanDown ^ 2) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G019082P07AtanDown ^ 2)) = N3.frac (-34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G019082P07AtanH0 = N3.frac (8947410037890530232930424459644320687767286996767329481930698102334251719537208274447933443029882539555687695092337927656653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a4081a8beb950ece
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G019082P07AtanH1 = N3.frac (2467022448492287350829739762436938753146577456434584359680204228037106570002019329008801382089048603) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_45f50c6af16d2899
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-34774584503866313929 : Int) * (2467022448492287350829739762436938753146577456434584359680204228037106570002019329008801382089048603 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-85789680608030227335471346115456785143575385929990027536568079092290751146464943787706085795046369716795793232136891187 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH1) = N3.frac (-85789680608030227335471346115456785143575385929990027536568079092290751146464943787706085795046369716795793232136891187) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-85789680608030227335471346115456785143575385929990027536568079092290751146464943787706085795046369716795793232136891187 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8947410037890530232930424459644320687767286996767329481930698102334251719537208274447933443029882539555687695092337927656653 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH1)) = N3.frac (8947410037890530232930424459644320687767286996767329481930698102334251719537208274447933443029882539555687695092337927656653) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8947410037890530232930424459644320687767286996767329481930698102334251719537208274447933443029882539555687695092337927656653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8947410037890530232930424459644320687767286996767329481930698102334251719537208274447933443029882539555687695092337927656653 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G019082P07AtanDown ^ 2)) * q11EdgeS003G019082P07AtanH1)) = q11EdgeS003G019082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G019082P07AtanDown ^ 2) 0 5 q11EdgeS003G019082P07AtanH1 q11EdgeS003G019082P07AtanH0 q11EdgeS003G019082P07AtanH1_exact hBridge33
theorem q11EdgeS003G019082P07AtanP0_exact : (q11EdgeS003G019082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G019082P07AtanP0 := by
  have hBridge1 : q11EdgeS003G019082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G019082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f43c9494f97fa171 : q11EdgeS003G019082P07AtanP1 = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P07AtanP1_exact : (q11EdgeS003G019082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G019082P07AtanP1 := by
  have hBridge1 : q11EdgeS003G019082P07AtanP1 = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f43c9494f97fa171
  have hBridge2 : q11EdgeS003G019082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5896997923 : Int) * (-5896997923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34774584503866313929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P07AtanDown ^ 2) = (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) := pow_two q11EdgeS003G019082P07AtanDown
  have hBridge10 : (q11EdgeS003G019082P07AtanDown ^ 2) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (34774584503866313929 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34774584503866313929 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P07AtanP0 * (q11EdgeS003G019082P07AtanDown ^ 2)) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34774584503866313929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (34774584503866313929 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P07AtanP0 * (q11EdgeS003G019082P07AtanDown ^ 2)) = q11EdgeS003G019082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P07AtanDown ^ 2) 0 q11EdgeS003G019082P07AtanP0 q11EdgeS003G019082P07AtanP1 q11EdgeS003G019082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c2ce7bedc5c8042f : q11EdgeS003G019082P07AtanP2 = N3.frac (1209271727416539170870023384397579417041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P07AtanP2_exact : (q11EdgeS003G019082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G019082P07AtanP2 := by
  have hBridge1 : q11EdgeS003G019082P07AtanP2 = N3.frac (1209271727416539170870023384397579417041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2ce7bedc5c8042f
  have hBridge2 : q11EdgeS003G019082P07AtanP1 = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f43c9494f97fa171
  have hBridge3 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5896997923 : Int) * (-5896997923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34774584503866313929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P07AtanDown ^ 2) = (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) := pow_two q11EdgeS003G019082P07AtanDown
  have hBridge10 : (q11EdgeS003G019082P07AtanDown ^ 2) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34774584503866313929 : Int) * (34774584503866313929 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1209271727416539170870023384397579417041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P07AtanP1 * (q11EdgeS003G019082P07AtanDown ^ 2)) = N3.frac (1209271727416539170870023384397579417041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1209271727416539170870023384397579417041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1209271727416539170870023384397579417041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P07AtanP1 * (q11EdgeS003G019082P07AtanDown ^ 2)) = q11EdgeS003G019082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P07AtanDown ^ 2) 1 q11EdgeS003G019082P07AtanP1 q11EdgeS003G019082P07AtanP2 q11EdgeS003G019082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_211ae2785d5182f9 : q11EdgeS003G019082P07AtanP3 = N3.frac (42051921873182832218636023279018489493005077038489318264089) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P07AtanP3_exact : (q11EdgeS003G019082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G019082P07AtanP3 := by
  have hBridge1 : q11EdgeS003G019082P07AtanP3 = N3.frac (42051921873182832218636023279018489493005077038489318264089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_211ae2785d5182f9
  have hBridge2 : q11EdgeS003G019082P07AtanP2 = N3.frac (1209271727416539170870023384397579417041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c2ce7bedc5c8042f
  have hBridge3 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5896997923 : Int) * (-5896997923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34774584503866313929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P07AtanDown ^ 2) = (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) := pow_two q11EdgeS003G019082P07AtanDown
  have hBridge10 : (q11EdgeS003G019082P07AtanDown ^ 2) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1209271727416539170870023384397579417041 : Int) * (34774584503866313929 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (42051921873182832218636023279018489493005077038489318264089 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P07AtanP2 * (q11EdgeS003G019082P07AtanDown ^ 2)) = N3.frac (42051921873182832218636023279018489493005077038489318264089) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42051921873182832218636023279018489493005077038489318264089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (42051921873182832218636023279018489493005077038489318264089 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P07AtanP2 * (q11EdgeS003G019082P07AtanDown ^ 2)) = q11EdgeS003G019082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P07AtanDown ^ 2) 2 q11EdgeS003G019082P07AtanP2 q11EdgeS003G019082P07AtanP3 q11EdgeS003G019082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5ae932a246c0d7c9 : q11EdgeS003G019082P07AtanP4 = N3.frac (1462338110728980614215787422030777970121704649779302227743585566342661401195681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P07AtanP4_exact : (q11EdgeS003G019082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G019082P07AtanP4 := by
  have hBridge1 : q11EdgeS003G019082P07AtanP4 = N3.frac (1462338110728980614215787422030777970121704649779302227743585566342661401195681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ae932a246c0d7c9
  have hBridge2 : q11EdgeS003G019082P07AtanP3 = N3.frac (42051921873182832218636023279018489493005077038489318264089) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_211ae2785d5182f9
  have hBridge3 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5896997923 : Int) * (-5896997923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34774584503866313929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P07AtanDown ^ 2) = (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) := pow_two q11EdgeS003G019082P07AtanDown
  have hBridge10 : (q11EdgeS003G019082P07AtanDown ^ 2) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42051921873182832218636023279018489493005077038489318264089 : Int) * (34774584503866313929 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1462338110728980614215787422030777970121704649779302227743585566342661401195681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P07AtanP3 * (q11EdgeS003G019082P07AtanDown ^ 2)) = N3.frac (1462338110728980614215787422030777970121704649779302227743585566342661401195681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1462338110728980614215787422030777970121704649779302227743585566342661401195681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1462338110728980614215787422030777970121704649779302227743585566342661401195681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P07AtanP3 * (q11EdgeS003G019082P07AtanDown ^ 2)) = q11EdgeS003G019082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P07AtanDown ^ 2) 3 q11EdgeS003G019082P07AtanP3 q11EdgeS003G019082P07AtanP4 q11EdgeS003G019082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_72b5b80ca022e33c : q11EdgeS003G019082P07AtanP5 = N3.frac (50852200204769151174327803034159924444236291960381144182373343588788989966321595331918018704940649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P07AtanP5_exact : (q11EdgeS003G019082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G019082P07AtanP5 := by
  have hBridge1 : q11EdgeS003G019082P07AtanP5 = N3.frac (50852200204769151174327803034159924444236291960381144182373343588788989966321595331918018704940649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72b5b80ca022e33c
  have hBridge2 : q11EdgeS003G019082P07AtanP4 = N3.frac (1462338110728980614215787422030777970121704649779302227743585566342661401195681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5ae932a246c0d7c9
  have hBridge3 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5896997923 : Int) * (-5896997923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34774584503866313929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P07AtanDown ^ 2) = (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) := pow_two q11EdgeS003G019082P07AtanDown
  have hBridge10 : (q11EdgeS003G019082P07AtanDown ^ 2) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1462338110728980614215787422030777970121704649779302227743585566342661401195681 : Int) * (34774584503866313929 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (50852200204769151174327803034159924444236291960381144182373343588788989966321595331918018704940649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P07AtanP4 * (q11EdgeS003G019082P07AtanDown ^ 2)) = N3.frac (50852200204769151174327803034159924444236291960381144182373343588788989966321595331918018704940649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (50852200204769151174327803034159924444236291960381144182373343588788989966321595331918018704940649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (50852200204769151174327803034159924444236291960381144182373343588788989966321595331918018704940649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P07AtanP4 * (q11EdgeS003G019082P07AtanDown ^ 2)) = q11EdgeS003G019082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P07AtanDown ^ 2) 4 q11EdgeS003G019082P07AtanP4 q11EdgeS003G019082P07AtanP5 q11EdgeS003G019082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_06fc9b6057594f74 : q11EdgeS003G019082P07AtanP6 = N3.frac (1768364133228272720476932038725560971182651451435283109950357581077143358849140191193219113452835180140335072346999921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P07AtanP6_exact : (q11EdgeS003G019082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G019082P07AtanP6 := by
  have hBridge1 : q11EdgeS003G019082P07AtanP6 = N3.frac (1768364133228272720476932038725560971182651451435283109950357581077143358849140191193219113452835180140335072346999921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_06fc9b6057594f74
  have hBridge2 : q11EdgeS003G019082P07AtanP5 = N3.frac (50852200204769151174327803034159924444236291960381144182373343588788989966321595331918018704940649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_72b5b80ca022e33c
  have hBridge3 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-5896997923 : Int) * (-5896997923 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (34774584503866313929 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G019082P07AtanDown ^ 2) = (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanDown) := pow_two q11EdgeS003G019082P07AtanDown
  have hBridge10 : (q11EdgeS003G019082P07AtanDown ^ 2) = N3.frac (34774584503866313929) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (50852200204769151174327803034159924444236291960381144182373343588788989966321595331918018704940649 : Int) * (34774584503866313929 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1768364133228272720476932038725560971182651451435283109950357581077143358849140191193219113452835180140335072346999921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G019082P07AtanP5 * (q11EdgeS003G019082P07AtanDown ^ 2)) = N3.frac (1768364133228272720476932038725560971182651451435283109950357581077143358849140191193219113452835180140335072346999921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1768364133228272720476932038725560971182651451435283109950357581077143358849140191193219113452835180140335072346999921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1768364133228272720476932038725560971182651451435283109950357581077143358849140191193219113452835180140335072346999921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G019082P07AtanP5 * (q11EdgeS003G019082P07AtanDown ^ 2)) = q11EdgeS003G019082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G019082P07AtanDown ^ 2) 5 q11EdgeS003G019082P07AtanP5 q11EdgeS003G019082P07AtanP6 q11EdgeS003G019082P07AtanP5_exact hBridge19
def q11EdgeS003G019082P07AtanSeries : QI := ⟨((-829222964025569130916035274124262897837747435237758134364083134983402133558146091213406588665147054709946241226320358357259374142366418030558408976809958902667 : Rat) / (45045 * 2 ^ 520)), ((-829222963884949967467051403989412536049883359738829438361426364397418876164985898150991168036003682162398345377256458739148788832901178648915477208120240829557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G019082P07AtanShifted : QI := ⟨((3533126582075955067520480164219975281681092883778355686242982123153227273379677316408618449269748443886545365118213506563377767156616929465253151332730105262471460504926722149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3533126582089365556007552983046215218166309386634948823361756392608272825591375257195116348642353842962569286594831235754877753581644251722478673537905214581552518730975504283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G019082P07AtanPositive : QI := ⟨((19628246396371131373965415644819183238763123427296977734526025934064344328593326395413489599057533508524107539403021858655351461878087843684625098440709729561932401001170507877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19628246396384541862526213403611764030515711995100370473550599524001394807526161766037932671859663190262489911534049764226282293646378137641155716306439542646057050989851010971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G019082P07AtanValue : QI := ⟨((731824439447 : Rat) / 549755813888), ((91478054931 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_e69dcef060b0bf57 : q11EdgeS003G019082P07AtanSeries.lo = N3.frac (-829222964025569130916035274124262897837747435237758134364083134983402133558146091213406588665147054709946241226320358357259374142366418030558408976809958902667) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a82e12203acfb86 : q11EdgeS003G019082P07AtanSeries.hi = N3.frac (-829222963884949967467051403989412536049883359738829438361426364397418876164985898150991168036003682162398345377256458739148788832901178648915477208120240829557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P07AtanSeries_exact : atser q11EdgeS003G019082P07AtanRatio = q11EdgeS003G019082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G019082P07AtanRatio q11EdgeS003G019082P07AtanDown q11EdgeS003G019082P07AtanUp q11EdgeS003G019082P07AtanH0 q11EdgeS003G019082P07AtanP6 q11EdgeS003G019082P07AtanSeries
    q11EdgeS003G019082P07AtanDown_exact q11EdgeS003G019082P07AtanUp_exact q11EdgeS003G019082P07AtanH0_exact q11EdgeS003G019082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P07AtanDown = N3.frac (-5896997923) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G019082P07AtanUp = N3.frac (-2948498961) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G019082P07AtanH0 = N3.frac (8947410037890530232930424459644320687767286996767329481930698102334251719537208274447933443029882539555687695092337927656653) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a4081a8beb950ece
  have hBridge7 : q11EdgeS003G019082P07AtanP6 = N3.frac (1768364133228272720476932038725560971182651451435283109950357581077143358849140191193219113452835180140335072346999921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_06fc9b6057594f74
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-5896997923 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5896997922 rfl
  have hBridge11 : q11EdgeS003G019082P07AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-5896997923 : Int) * (8947410037890530232930424459644320687767286996767329481930698102334251719537208274447933443029882539555687695092337927656653 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-52762858409669808084959419242030956414509622927281849669201992739405123841870095715637877485189456162693855680796174052605406998131719 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanH0) = N3.frac (-52762858409669808084959419242030956414509622927281849669201992739405123841870095715637877485189456162693855680796174052605406998131719) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G019082P07AtanDown) = N3.frac (5896997923) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-5896997923) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (5896997923 : Int) * (1768364133228272720476932038725560971182651451435283109950357581077143358849140191193219113452835180140335072346999921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10428039620754819517530027801776788614073958462746799868294239288719218489906623377802236003715270415748886770154313269418164083 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G019082P07AtanDown) * q11EdgeS003G019082P07AtanP6) = N3.frac (10428039620754819517530027801776788614073958462746799868294239288719218489906623377802236003715270415748886770154313269418164083) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (10428039620754819517530027801776788614073958462746799868294239288719218489906623377802236003715270415748886770154313269418164083 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10428039620754819517530027801776788614073958462746799868294239288719218489906623377802236003715270415748886770154313269418164083 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G019082P07AtanDown) * q11EdgeS003G019082P07AtanP6) / (13 : Rat)) = N3.frac (10428039620754819517530027801776788614073958462746799868294239288719218489906623377802236003715270415748886770154313269418164083) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-52762858409669808084959419242030956414509622927281849669201992739405123841870095715637877485189456162693855680796174052605406998131719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10428039620754819517530027801776788614073958462746799868294239288719218489906623377802236003715270415748886770154313269418164083 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-829222964025569130916035274124262897837747435237758134364083134983402133558146091213406588665147054709946241226320358357259374142366418030558408976809958902667 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanH0) - (((-q11EdgeS003G019082P07AtanDown) * q11EdgeS003G019082P07AtanP6) / (13 : Rat))) = N3.frac (-829222964025569130916035274124262897837747435237758134364083134983402133558146091213406588665147054709946241226320358357259374142366418030558408976809958902667) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-52762858409669808084959419242030956414509622927281849669201992739405123841870095715637877485189456162693855680796174052605406998131719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10428039620754819517530027801776788614073958462746799868294239288719218489906623377802236003715270415748886770154313269418164083 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-829222964025569130916035274051996583265916535981275041697769989887869601411310768126127510394322870574893341218150862851512550161226632713389018019742081807477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanH0) + (((-q11EdgeS003G019082P07AtanDown) * q11EdgeS003G019082P07AtanP6) / (13 : Rat))) = N3.frac (-829222964025569130916035274051996583265916535981275041697769989887869601411310768126127510394322870574893341218150862851512550161226632713389018019742081807477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-2948498961 : Int) * 1099511627776 - (-5896997923 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G019082P07AtanUp - q11EdgeS003G019082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-829222964025569130916035274051996583265916535981275041697769989887869601411310768126127510394322870574893341218150862851512550161226632713389018019742081807477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-829222963884949967467051403989412536049883359738829438361426364397418876164985898150991168036003682162398345377256458739148788832901178648915477208120240829557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanH0) + (((-q11EdgeS003G019082P07AtanDown) * q11EdgeS003G019082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P07AtanUp - q11EdgeS003G019082P07AtanDown)) = N3.frac (-829222963884949967467051403989412536049883359738829438361426364397418876164985898150991168036003682162398345377256458739148788832901178648915477208120240829557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G019082P07AtanSeries.lo = N3.frac (-829222964025569130916035274124262897837747435237758134364083134983402133558146091213406588665147054709946241226320358357259374142366418030558408976809958902667) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e69dcef060b0bf57
  have hBridge53 : q11EdgeS003G019082P07AtanSeries.hi = N3.frac (-829222963884949967467051403989412536049883359738829438361426364397418876164985898150991168036003682162398345377256458739148788832901178648915477208120240829557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a82e12203acfb86
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-829222964025569130916035274124262897837747435237758134364083134983402133558146091213406588665147054709946241226320358357259374142366418030558408976809958902667 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-829222964025569130916035274124262897837747435237758134364083134983402133558146091213406588665147054709946241226320358357259374142366418030558408976809958902667 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanH0) - (((-q11EdgeS003G019082P07AtanDown) * q11EdgeS003G019082P07AtanP6) / (13 : Rat))) = q11EdgeS003G019082P07AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-829222963884949967467051403989412536049883359738829438361426364397418876164985898150991168036003682162398345377256458739148788832901178648915477208120240829557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-829222963884949967467051403989412536049883359738829438361426364397418876164985898150991168036003682162398345377256458739148788832901178648915477208120240829557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G019082P07AtanDown * q11EdgeS003G019082P07AtanH0) + (((-q11EdgeS003G019082P07AtanDown) * q11EdgeS003G019082P07AtanP6) / (13 : Rat))) + (q11EdgeS003G019082P07AtanUp - q11EdgeS003G019082P07AtanDown)) = q11EdgeS003G019082P07AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4ccc2e45a2aa9e36 : q11EdgeS003G019082P07AtanShifted.lo = N3.frac (3533126582075955067520480164219975281681092883778355686242982123153227273379677316408618449269748443886545365118213506563377767156616929465253151332730105262471460504926722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_934641e42c9c603c : q11EdgeS003G019082P07AtanShifted.hi = N3.frac (3533126582089365556007552983046215218166309386634948823361756392608272825591375257195116348642353842962569286594831235754877753581644251722478673537905214581552518730975504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P07AtanShifted_exact : atanS q11EdgeS003G019082P07AtanReduced = q11EdgeS003G019082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G019082P07AtanReduced q11EdgeS003G019082P07AtanRatio q11EdgeS003G019082P07AtanIndex q11EdgeS003G019082P07AtanSeries q11EdgeS003G019082P07AtanShifted
    q11EdgeS003G019082P07AtanIndex_exact q11EdgeS003G019082P07AtanRatio_exact q11EdgeS003G019082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G019082P07AtanSeries.lo = N3.frac (-829222964025569130916035274124262897837747435237758134364083134983402133558146091213406588665147054709946241226320358357259374142366418030558408976809958902667) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e69dcef060b0bf57
  have hBridge9 : q11EdgeS003G019082P07AtanSeries.hi = N3.frac (-829222963884949967467051403989412536049883359738829438361426364397418876164985898150991168036003682162398345377256458739148788832901178648915477208120240829557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a82e12203acfb86
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-829222964025569130916035274124262897837747435237758134364083134983402133558146091213406588665147054709946241226320358357259374142366418030558408976809958902667 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3533126582075955067520480164219975281681092883778355686242982123153227273379677316408618449269748443886545365118213506563377767156616929465253151332730105262471460504926722149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G019082P07AtanSeries.lo) = N3.frac (3533126582075955067520480164219975281681092883778355686242982123153227273379677316408618449269748443886545365118213506563377767156616929465253151332730105262471460504926722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-829222963884949967467051403989412536049883359738829438361426364397418876164985898150991168036003682162398345377256458739148788832901178648915477208120240829557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3533126582089365556007552983046215218166309386634948823361756392608272825591375257195116348642353842962569286594831235754877753581644251722478673537905214581552518730975504283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G019082P07AtanSeries.hi) = N3.frac (3533126582089365556007552983046215218166309386634948823361756392608272825591375257195116348642353842962569286594831235754877753581644251722478673537905214581552518730975504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G019082P07AtanShifted.lo = N3.frac (3533126582075955067520480164219975281681092883778355686242982123153227273379677316408618449269748443886545365118213506563377767156616929465253151332730105262471460504926722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ccc2e45a2aa9e36
  have hBridge21 : q11EdgeS003G019082P07AtanShifted.hi = N3.frac (3533126582089365556007552983046215218166309386634948823361756392608272825591375257195116348642353842962569286594831235754877753581644251722478673537905214581552518730975504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_934641e42c9c603c
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3533126582075955067520480164219975281681092883778355686242982123153227273379677316408618449269748443886545365118213506563377767156616929465253151332730105262471460504926722149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3533126582075955067520480164219975281681092883778355686242982123153227273379677316408618449269748443886545365118213506563377767156616929465253151332730105262471460504926722149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G019082P07AtanSeries.lo) = q11EdgeS003G019082P07AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3533126582089365556007552983046215218166309386634948823361756392608272825591375257195116348642353842962569286594831235754877753581644251722478673537905214581552518730975504283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3533126582089365556007552983046215218166309386634948823361756392608272825591375257195116348642353842962569286594831235754877753581644251722478673537905214581552518730975504283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G019082P07AtanSeries.hi) = q11EdgeS003G019082P07AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G019082P07AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_b1c0f8daa7ae412a : q11EdgeS003G019082P07AtanPositive.lo = N3.frac (19628246396371131373965415644819183238763123427296977734526025934064344328593326395413489599057533508524107539403021858655351461878087843684625098440709729561932401001170507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7420a30ed8b1eeb0 : q11EdgeS003G019082P07AtanPositive.hi = N3.frac (19628246396384541862526213403611764030515711995100370473550599524001394807526161766037932671859663190262489911534049764226282293646378137641155716306439542646057050989851010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G019082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G019082P07AtanPositive_exact : atanP q11EdgeS003G019082P07AtanMagnitude = q11EdgeS003G019082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G019082P07AtanMagnitude q11EdgeS003G019082P07AtanReduced q11EdgeS003G019082P07AtanShifted q11EdgeS003G019082P07AtanPositive
    q11EdgeS003G019082P07AtanReduced_exact q11EdgeS003G019082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P07AtanMagnitude = N3.frac (196627423358094430507) (48037876021875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48037876021875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48037876021874999999 rfl
  have hInt7 : (1 : Int) * 48037876021875000000 < (196627423358094430507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 148589547336219430506 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G019082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G019082P07AtanShifted.lo = N3.frac (3533126582075955067520480164219975281681092883778355686242982123153227273379677316408618449269748443886545365118213506563377767156616929465253151332730105262471460504926722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4ccc2e45a2aa9e36
  have hBridge24 : q11EdgeS003G019082P07AtanShifted.hi = N3.frac (3533126582089365556007552983046215218166309386634948823361756392608272825591375257195116348642353842962569286594831235754877753581644251722478673537905214581552518730975504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_934641e42c9c603c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3533126582089365556007552983046215218166309386634948823361756392608272825591375257195116348642353842962569286594831235754877753581644251722478673537905214581552518730975504283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19628246396371131373965415644819183238763123427296977734526025934064344328593326395413489599057533508524107539403021858655351461878087843684625098440709729561932401001170507877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P07AtanShifted.hi) = N3.frac (19628246396371131373965415644819183238763123427296977734526025934064344328593326395413489599057533508524107539403021858655351461878087843684625098440709729561932401001170507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3533126582075955067520480164219975281681092883778355686242982123153227273379677316408618449269748443886545365118213506563377767156616929465253151332730105262471460504926722149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19628246396384541862526213403611764030515711995100370473550599524001394807526161766037932671859663190262489911534049764226282293646378137641155716306439542646057050989851010971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P07AtanShifted.lo) = N3.frac (19628246396384541862526213403611764030515711995100370473550599524001394807526161766037932671859663190262489911534049764226282293646378137641155716306439542646057050989851010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G019082P07AtanPositive.lo = N3.frac (19628246396371131373965415644819183238763123427296977734526025934064344328593326395413489599057533508524107539403021858655351461878087843684625098440709729561932401001170507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1c0f8daa7ae412a
  have hBridge46 : q11EdgeS003G019082P07AtanPositive.hi = N3.frac (19628246396384541862526213403611764030515711995100370473550599524001394807526161766037932671859663190262489911534049764226282293646378137641155716306439542646057050989851010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7420a30ed8b1eeb0
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19628246396371131373965415644819183238763123427296977734526025934064344328593326395413489599057533508524107539403021858655351461878087843684625098440709729561932401001170507877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19628246396371131373965415644819183238763123427296977734526025934064344328593326395413489599057533508524107539403021858655351461878087843684625098440709729561932401001170507877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G019082P07AtanShifted.hi) = q11EdgeS003G019082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19628246396384541862526213403611764030515711995100370473550599524001394807526161766037932671859663190262489911534049764226282293646378137641155716306439542646057050989851010971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19628246396384541862526213403611764030515711995100370473550599524001394807526161766037932671859663190262489911534049764226282293646378137641155716306439542646057050989851010971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G019082P07AtanShifted.lo) = q11EdgeS003G019082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G019082P07AtanValue_exact : atanI q11EdgeS003G019082P07AtanArgument = q11EdgeS003G019082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G019082P07AtanArgument q11EdgeS003G019082P07AtanMagnitude q11EdgeS003G019082P07AtanPositive q11EdgeS003G019082P07AtanValue
    q11EdgeS003G019082P07AtanMagnitude_exact q11EdgeS003G019082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P07AtanArgument = N3.frac (196627423358094430507) (48037876021875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (48037876021875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 48037876021874999999 rfl
  have hInt7 : (0 : Int) * 48037876021875000000 ≤ (196627423358094430507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196627423358094430507 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G019082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G019082P07AtanPositive.lo = N3.frac (19628246396371131373965415644819183238763123427296977734526025934064344328593326395413489599057533508524107539403021858655351461878087843684625098440709729561932401001170507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b1c0f8daa7ae412a
  have hBridge10 : q11EdgeS003G019082P07AtanPositive.hi = N3.frac (19628246396384541862526213403611764030515711995100370473550599524001394807526161766037932671859663190262489911534049764226282293646378137641155716306439542646057050989851010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7420a30ed8b1eeb0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1463648878894 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19628246396371131373965415644819183238763123427296977734526025934064344328593326395413489599057533508524107539403021858655351461878087843684625098440709729561932401001170507877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9979374891810048172158207501521256342595441298455059637670642101479437649451002789339204517254502292780798401303811936494266303133209487862644954192757980872957197164899991552 rfl
  have hInt13 : (19628246396371131373965415644819183238763123427296977734526025934064344328593326395413489599057533508524107539403021858655351461878087843684625098440709729561932401001170507877 : Int) * 1099511627776 < ((1463648878894 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4765613101458122881316205487838664038564422797945925706556843866109597036453853743132485613627532983105370667348782403366752828977731265146073398333586211127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G019082P07AtanPositive.lo) = N3.frac (1463648878894) 1099511627776 := root129_rdn_cert (1463648878894 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1463648878896 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19628246396384541862526213403611764030515711995100370473550599524001394807526161766037932671859663190262489911534049764226282293646378137641155716306439542646057050989851010971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9979375005296048429846917204040868008552472422382140629429461597612616693855802806984394313986090375785299743025395061691720739668783769985540392004530522013317128443444330495 rfl
  have hInt17 : (19628246396384541862526213403611764030515711995100370473550599524001394807526161766037932671859663190262489911534049764226282293646378137641155716306439542646057050989851010971 : Int) * 1099511627776 ≤ (1463648878896 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4765612987972122623627495785319052372607391674018844714798024369976417992049053725487295816895944900100869325627199278169298392442156983023177960521813669986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G019082P07AtanPositive.hi) = N3.frac (1463648878896) 1099511627776 := root129_rup_cert (1463648878896 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G019082P07AtanValue.lo = N3.frac (731824439447) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G019082P07AtanValue.hi = N3.frac (91478054931) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1463648878894 : Int) * 549755813888 = (731824439447 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G019082P07AtanPositive.lo) = q11EdgeS003G019082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1463648878896 : Int) * 68719476736 = (91478054931 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G019082P07AtanPositive.hi) = q11EdgeS003G019082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G019082P07 : EV := ⟨⟨((-294801184035 : Rat) / 549755813888), ((-294801184033 : Rat) / 549755813888)⟩, ⟨((529912824241 : Rat) / 2199023255552), ((132478206061 : Rat) / 549755813888)⟩, ⟨((731824439447 : Rat) / 549755813888), ((91478054931 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS003G019082P07AtU_exact : edge q11EdgeS003G019082P07U q11EdgeS003G019082Y = q11EdgeS003G019082P07 := by
  refine q11Edge082_exact q11EdgeS003G019082P07U q11EdgeS003G019082Y q11EdgeS003G019082P07LogArgument q11EdgeS003G019082P07AtanArgument q11EdgeS003G019082P07LogValue q11EdgeS003G019082P07AtanValue q11EdgeS003G019082P07
    q11EdgeS003G019082P07LogArgument_exact q11EdgeS003G019082P07AtanArgument_exact q11EdgeS003G019082P07LogValue_exact q11EdgeS003G019082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G019082P07U = N3.frac (196627423358094430507) (159066285007767855625) := rfl
  have hBridge5 : q11EdgeS003G019082Y = N3.frac (76860601635000000) (254506056012428569) := rfl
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
  have hInt17 : 0 < (159066285007767855625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159066285007767855624 rfl
  have hInt18 : (0 : Int) * 159066285007767855625 ≤ (196627423358094430507 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 196627423358094430507 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G019082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (254506056012428569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 254506056012428568 rfl
  have hInt22 : (0 : Int) * 254506056012428569 ≤ (76860601635000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76860601635000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G019082P07LogValue.lo = N3.frac (529912824241) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G019082P07LogValue.hi = N3.frac (132478206061) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (529912824241 : Int) * (2199023255552 : Int) = (529912824241 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P07LogValue.lo) = N3.frac (529912824241) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (132478206061 : Int) * (549755813888 : Int) = (132478206061 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P07LogValue.hi) = N3.frac (132478206061) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G019082P07AtanValue.lo = N3.frac (731824439447) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G019082P07AtanValue.hi = N3.frac (91478054931) (68719476736) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((529912824241 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1669110431311 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P07LogValue.lo) - (1 : Rat)) = N3.frac (-1669110431311) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (159066285007767855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (196627423358094430507 : Int) * (-1669110431311 : Int) * (349790459906343959485145415680000 : Int) = (-328192883408799590906605686404677 : Int) * 159066285007767855625 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P07LogValue.lo) - (1 : Rat))) = N3.frac (-328192883408799590906605686404677) (349790459906343959485145415680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (76860601635000000 : Int) * (731824439447 : Int) * (2186190374414649746782158848 : Int) = (878882292298328854622578125 : Int) * 254506056012428569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G019082Y * q11EdgeS003G019082P07AtanValue.lo) = N3.frac (878882292298328854622578125) (2186190374414649746782158848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2186190374414649746782158848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (349790459906343959485145415680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-328192883408799590906605686404677 : Int) * 2186190374414649746782158848 + (878882292298328854622578125 : Int) * 349790459906343959485145415680000) * (349790459906343959485145415680000 : Int) = (-187571716641066974166993186404677 : Int) * 349790459906343959485145415680000 * 2186190374414649746782158848 := rfl
  have hBridge57 : ((q11EdgeS003G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P07AtanValue.lo)) = N3.frac (-187571716641066974166993186404677) (349790459906343959485145415680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((132478206061 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-417277607827 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P07LogValue.hi) - (1 : Rat)) = N3.frac (-417277607827) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (159066285007767855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (87447614976585989871286353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (196627423358094430507 : Int) * (-417277607827 : Int) * (87447614976585989871286353920000 : Int) = (-82048220852052427159132850778289 : Int) * 159066285007767855625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P07LogValue.hi) - (1 : Rat))) = N3.frac (-82048220852052427159132850778289) (87447614976585989871286353920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (254506056012428569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (273273796801831218347769856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (76860601635000000 : Int) * (91478054931 : Int) * (273273796801831218347769856 : Int) = (109860286537441225190390625 : Int) * 254506056012428569 * 68719476736 := rfl
  have hBridge72 : (q11EdgeS003G019082Y * q11EdgeS003G019082P07AtanValue.hi) = N3.frac (109860286537441225190390625) (273273796801831218347769856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (87447614976585989871286353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (273273796801831218347769856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (87447614976585989871286353920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-82048220852052427159132850778289 : Int) * 273273796801831218347769856 + (109860286537441225190390625 : Int) * 87447614976585989871286353920000) * (87447614976585989871286353920000 : Int) = (-46892929160071235098207850778289 : Int) * 87447614976585989871286353920000 * 273273796801831218347769856 := rfl
  have hBridge77 : ((q11EdgeS003G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P07AtanValue.hi)) = N3.frac (-46892929160071235098207850778289) (87447614976585989871286353920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (349790459906343959485145415680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-589602368070 : Int) * 349790459906343959485145415680000 ≤ (-187571716641066974166993186404677 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316613032596255037925108008091648 rfl
  have hInt80 : (-187571716641066974166993186404677 : Int) * 1099511627776 < ((-589602368070 : Int)+1) * 349790459906343959485145415680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33177427310088921560037407588351 rfl
  have hBridge81 : (rdn ((q11EdgeS003G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P07AtanValue.lo))) = N3.frac (-589602368070) 1099511627776 := root129_rdn_cert (-589602368070 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (87447614976585989871286353920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-589602368066 : Int)-1) * 87447614976585989871286353920000 < (-46892929160071235098207850778289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31774220220413569075221402484735 rfl
  have hInt84 : (-46892929160071235098207850778289 : Int) * 1099511627776 ≤ (-589602368066 : Int) * 87447614976585989871286353920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 55673394756172420796064951435264 rfl
  have hBridge85 : (rup ((q11EdgeS003G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P07AtanValue.hi))) = N3.frac (-589602368066) 1099511627776 := root129_rup_cert (-589602368066 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G019082P07.g.lo = N3.frac (-294801184035) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-589602368070 : Int) * 549755813888 = (-294801184035 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P07AtanValue.lo))) = q11EdgeS003G019082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G019082P07.g.hi = N3.frac (-294801184033) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-589602368066 : Int) * 549755813888 = (-294801184033 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G019082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS003G019082Y * q11EdgeS003G019082P07AtanValue.hi))) = q11EdgeS003G019082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G019082P07.l.lo = N3.frac (529912824241) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (529912824241 : Int) * 2199023255552 = (529912824241 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P07LogValue.lo) = q11EdgeS003G019082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G019082P07.l.hi = N3.frac (132478206061) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (132478206061 : Int) * 549755813888 = (132478206061 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G019082P07LogValue.hi) = q11EdgeS003G019082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G019082P07.a.lo = N3.frac (731824439447) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (731824439447 : Int) * 549755813888 = (731824439447 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G019082P07AtanValue.lo = q11EdgeS003G019082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G019082P07.a.hi = N3.frac (91478054931) (68719476736) := rfl
  have hInt112 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (91478054931 : Int) * 68719476736 = (91478054931 : Int) * 68719476736 := rfl
  have hBridge115 : q11EdgeS003G019082P07AtanValue.hi = q11EdgeS003G019082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G019082P07_exact : edge (q11EdgeS003G019082X - pinnedEdge 7) q11EdgeS003G019082Y = q11EdgeS003G019082P07 := by
  rw [q11EdgeS003G019082P07U_exact]
  exact q11EdgeS003G019082P07AtU_exact

end Li2Lean.P0.Q11Data
end
