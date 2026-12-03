/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G036.Coordinates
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
def q11EdgeS003G036082P06U : Rat := ((105212662018086008649 : Rat) / 82178501983928005000)
def q11EdgeS003G036082P06LogArgument : Rat := ((12730405010956752216136293484851702805201 : Rat) / 6753306188322459053755329023280025000000)
def q11EdgeS003G036082P06AtanArgument : Rat := ((105212662018086008649 : Rat) / 40751696431250000000)
theorem q11EdgeS003G036082P06U_exact : q11EdgeS003G036082X - pinnedEdge 6 = q11EdgeS003G036082P06U := by
  have hBridge1 : q11EdgeS003G036082X = N3.frac (187391164002014013649) (82178501983928005000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187391164002014013649 : Int) * 32 - (32 : Int) * 82178501983928005000) * (82178501983928005000 : Int) = (105212662018086008649 : Int) * 82178501983928005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G036082X - pinnedEdge 6) = N3.frac (105212662018086008649) (82178501983928005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G036082P06U = N3.frac (105212662018086008649) (82178501983928005000) := rfl
  have hInt9 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (105212662018086008649 : Int) * 82178501983928005000 = (105212662018086008649 : Int) * 82178501983928005000 := rfl
  have hBridge12 : (q11EdgeS003G036082X - pinnedEdge 6) = q11EdgeS003G036082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G036082P06LogArgument_exact : q11EdgeS003G036082P06U ^ 2 + q11EdgeS003G036082Y ^ 2 = q11EdgeS003G036082P06LogArgument := by
  have hBridge1 : q11EdgeS003G036082P06U = N3.frac (105212662018086008649) (82178501983928005000) := rfl
  have hInt2 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (105212662018086008649 : Int) * (105212662018086008649 : Int) * (6753306188322459053755329023280025000000 : Int) = (11069704248931998230159730984851702805201 : Int) * 82178501983928005000 * 82178501983928005000 := rfl
  have hBridge6 : (q11EdgeS003G036082P06U * q11EdgeS003G036082P06U) = N3.frac (11069704248931998230159730984851702805201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06U ^ 2) = (q11EdgeS003G036082P06U * q11EdgeS003G036082P06U) := pow_two q11EdgeS003G036082P06U
  have hBridge8 : (q11EdgeS003G036082P06U ^ 2) = N3.frac (11069704248931998230159730984851702805201) (6753306188322459053755329023280025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt10 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8150339286250000 : Int) * (8150339286250000 : Int) * (270132247532898362150213160931201 : Int) = (66428030480990159439062500000000 : Int) * 16435700396785601 * 16435700396785601 := rfl
  have hBridge14 : (q11EdgeS003G036082Y * q11EdgeS003G036082Y) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G036082Y ^ 2) = (q11EdgeS003G036082Y * q11EdgeS003G036082Y) := pow_two q11EdgeS003G036082Y
  have hBridge16 : (q11EdgeS003G036082Y ^ 2) = N3.frac (66428030480990159439062500000000) (270132247532898362150213160931201) := hBridge15.trans hBridge14
  have hInt17 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (270132247532898362150213160931201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11069704248931998230159730984851702805201 : Int) * 270132247532898362150213160931201 + (66428030480990159439062500000000 : Int) * 6753306188322459053755329023280025000000) * (6753306188322459053755329023280025000000 : Int) = (12730405010956752216136293484851702805201 : Int) * 6753306188322459053755329023280025000000 * 270132247532898362150213160931201 := rfl
  have hBridge21 : ((q11EdgeS003G036082P06U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = N3.frac (12730405010956752216136293484851702805201) (6753306188322459053755329023280025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G036082P06LogArgument = N3.frac (12730405010956752216136293484851702805201) (6753306188322459053755329023280025000000) := rfl
  have hInt23 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12730405010956752216136293484851702805201 : Int) * 6753306188322459053755329023280025000000 = (12730405010956752216136293484851702805201 : Int) * 6753306188322459053755329023280025000000 := rfl
  have hBridge26 : ((q11EdgeS003G036082P06U ^ 2) + (q11EdgeS003G036082Y ^ 2)) = q11EdgeS003G036082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G036082P06AtanArgument_exact : q11EdgeS003G036082P06U / q11EdgeS003G036082Y = q11EdgeS003G036082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G036082P06U = N3.frac (105212662018086008649) (82178501983928005000) := rfl
  have hBridge2 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
  have hInt3 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8150339286250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (105212662018086008649 : Int) * 16435700396785601 * (40751696431250000000 : Int) = (105212662018086008649 : Int) * 82178501983928005000 * (8150339286250000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G036082P06U / q11EdgeS003G036082Y) = N3.frac (105212662018086008649) (40751696431250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G036082P06AtanArgument = N3.frac (105212662018086008649) (40751696431250000000) := rfl
  have hInt10 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (105212662018086008649 : Int) * 40751696431250000000 = (105212662018086008649 : Int) * 40751696431250000000 := rfl
  have hBridge13 : (q11EdgeS003G036082P06U / q11EdgeS003G036082Y) = q11EdgeS003G036082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G036082P06LogK : Int := 1
def q11EdgeS003G036082P06LogDown : Rat := ((518162065569 : Rat) / 549755813888)
def q11EdgeS003G036082P06LogUp : Rat := ((1036324131139 : Rat) / 1099511627776)
def q11EdgeS003G036082P06LogY : Rat := ((-31593748319 : Rat) / 1067917879457)
theorem q11EdgeS003G036082P06LogK_exact : logRed q11EdgeS003G036082P06LogArgument = q11EdgeS003G036082P06LogK := by
  have hBridge1 : q11EdgeS003G036082P06LogArgument = N3.frac (12730405010956752216136293484851702805201) (6753306188322459053755329023280025000000) := rfl
  have hInt2 : (6753306188322459053755329023280025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2247130278249344435784870064541261234801 : Int) * 12730405010956752216136293484851702805201 + (-4235981274470264666563698983011419709153 : Int) * 6753306188322459053755329023280025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G036082P06LogArgument.num = (12730405010956752216136293484851702805201 : Int) ∧ q11EdgeS003G036082P06LogArgument.den = (6753306188322459053755329023280025000000 : Nat) := N3.canonical hInt2 (2247130278249344435784870064541261234801) (-4235981274470264666563698983011419709153) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 12730405010956752216136293484851702805201 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (12730405010956752216136293484851702805201 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 12730405010956752216136293484851702805201 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 6753306188322459053755329023280025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6753306188322459053755329023280025000000 : Nat) < 2 ^ (132 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6753306188322459053755329023280025000000 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (13506612376644918107510658046560050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12730405010956752216136293484851702805201 : Int) * 1 * (13506612376644918107510658046560050000000 : Int) = (12730405010956752216136293484851702805201 : Int) * 6753306188322459053755329023280025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G036082P06LogArgument / pow2z (1 : Int)) = N3.frac (12730405010956752216136293484851702805201) (13506612376644918107510658046560050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (13506612376644918107510658046560050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13506612376644918107510658046560049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (12730405010956752216136293484851702805201 : Int) * 3 ≤ (4 : Int) * 13506612376644918107510658046560050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15835234473709415781633751731685091584397 rfl
  have hBridge42 : (q11EdgeS003G036082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (13506612376644918107510658046560050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13506612376644918107510658046560049999999 rfl
  have hInt45 : (2 : Int) * 13506612376644918107510658046560050000000 ≤ (12730405010956752216136293484851702805201 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11177990279580420433387564361435008415603 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G036082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 132 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G036082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G036082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 12730405010956752216136293484851702805201 : Int) - (Nat.log2 6753306188322459053755329023280025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G036082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G036082P06LogDown_exact : rdn (q11EdgeS003G036082P06LogArgument / pow2z q11EdgeS003G036082P06LogK) = q11EdgeS003G036082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G036082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P06LogArgument = N3.frac (12730405010956752216136293484851702805201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13506612376644918107510658046560050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12730405010956752216136293484851702805201 : Int) * 1 * (13506612376644918107510658046560050000000 : Int) = (12730405010956752216136293484851702805201 : Int) * 6753306188322459053755329023280025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P06LogArgument / pow2z q11EdgeS003G036082P06LogK) = N3.frac (12730405010956752216136293484851702805201) (13506612376644918107510658046560050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13506612376644918107510658046560050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1036324131138 : Int) * 13506612376644918107510658046560050000000 ≤ (12730405010956752216136293484851702805201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 503782993165450824587183320100048862976 rfl
  have hInt18 : (12730405010956752216136293484851702805201 : Int) * 1099511627776 < ((1036324131138 : Int)+1) * 13506612376644918107510658046560050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13002829383479467282923474726460001137023 rfl
  have hBridge19 : (rdn (q11EdgeS003G036082P06LogArgument / pow2z q11EdgeS003G036082P06LogK)) = N3.frac (1036324131138) 1099511627776 := root129_rdn_cert (1036324131138 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P06LogDown = N3.frac (518162065569) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1036324131138 : Int) * 549755813888 = (518162065569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G036082P06LogArgument / pow2z q11EdgeS003G036082P06LogK)) = q11EdgeS003G036082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P06LogUp_exact : rup (q11EdgeS003G036082P06LogArgument / pow2z q11EdgeS003G036082P06LogK) = q11EdgeS003G036082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G036082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G036082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G036082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P06LogArgument = N3.frac (12730405010956752216136293484851702805201) (6753306188322459053755329023280025000000) := rfl
  have hInt10 : (6753306188322459053755329023280025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (13506612376644918107510658046560050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12730405010956752216136293484851702805201 : Int) * 1 * (13506612376644918107510658046560050000000 : Int) = (12730405010956752216136293484851702805201 : Int) * 6753306188322459053755329023280025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P06LogArgument / pow2z q11EdgeS003G036082P06LogK) = N3.frac (12730405010956752216136293484851702805201) (13506612376644918107510658046560050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (13506612376644918107510658046560050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1036324131139 : Int)-1) * 13506612376644918107510658046560050000000 < (12730405010956752216136293484851702805201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 503782993165450824587183320100048862975 rfl
  have hInt18 : (12730405010956752216136293484851702805201 : Int) * 1099511627776 ≤ (1036324131139 : Int) * 13506612376644918107510658046560050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13002829383479467282923474726460001137024 rfl
  have hBridge19 : (rup (q11EdgeS003G036082P06LogArgument / pow2z q11EdgeS003G036082P06LogK)) = N3.frac (1036324131139) 1099511627776 := root129_rup_cert (1036324131139 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G036082P06LogUp = N3.frac (1036324131139) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1036324131139 : Int) * 1099511627776 = (1036324131139 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G036082P06LogArgument / pow2z q11EdgeS003G036082P06LogK)) = q11EdgeS003G036082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G036082P06LogY_exact : logCoordinate q11EdgeS003G036082P06LogDown = q11EdgeS003G036082P06LogY := by
  have hBridge1 : q11EdgeS003G036082P06LogDown = N3.frac (518162065569) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((518162065569 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-31593748319 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G036082P06LogDown - (1 : Rat)) = N3.frac (-31593748319) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((518162065569 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1067917879457 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G036082P06LogDown + (1 : Rat)) = N3.frac (1067917879457) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-31593748319 : Int) * 549755813888 * (1067917879457 : Int) = (-31593748319 : Int) * 549755813888 * (1067917879457 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G036082P06LogDown - (1 : Rat)) / (q11EdgeS003G036082P06LogDown + (1 : Rat))) = N3.frac (-31593748319) (1067917879457) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G036082P06LogDown = ((q11EdgeS003G036082P06LogDown - (1 : Rat)) / (q11EdgeS003G036082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G036082P06LogDown = N3.frac (-31593748319) (1067917879457) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hInt23 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-31593748319 : Int) * 1067917879457 = (-31593748319 : Int) * 1067917879457 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G036082P06LogDown = q11EdgeS003G036082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G036082P06LogH0 : Rat := ((955235661913954268166919350079794415297690551167875185593359415641630255335533662889866758750640785673448737136718679620916 : Rat) / 954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255)
def q11EdgeS003G036082P06LogH1 : Rat := ((279264000629106622889845560088116093021949991950580670285925311392366165010443709348817041233112901 : Rat) / 837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495)
def q11EdgeS003G036082P06LogH2 : Rat := ((146937940644982774145424998989537100070143631867874985376540530939339586976 : Rat) / 734230371274297603601140626614453511003901806721836678545011227759274014255)
def q11EdgeS003G036082P06LogH3 : Rat := ((128849393462527771572926521228309557532704491953775 : Rat) / 901331741079885888824869997212534426712746777911093)
def q11EdgeS003G036082P06LogH4 : Rat := ((12553918054298890246695188 : Rat) / 112904411129129622678870051)
def q11EdgeS003G036082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P06LogP1 : Rat := ((998164932844315325761 : Rat) / 1140448597263935582614849)
def q11EdgeS003G036082P06LogP2 : Rat := ((996333233160096524162441195818903550229121 : Rat) / 1300623003001278338852626258603945781692275292801)
def q11EdgeS003G036082P06LogP3 : Rat := ((994504894767807310476116737442989892457853089558311723303686081 : Rat) / 1483293679342015360810385104271623254553336983276437734434366116685402049)
def q11EdgeS003G036082P06LogP4 : Rat := ((992679911499251264047286204654163631066322759221344719599332902657048500611596432641 : Rat) / 1691620195936063282834710311954459234286893064997398310555586977513435383550652326184710282425601)
def q11EdgeS003G036082P06LogP5 : Rat := ((990858277197551018882564460164836803510770624956986845235765227659023397038847718855202995171551408564801 : Rat) / 1929205879558627234589489441364797811010922047556985493747203524719558877928919902146132084775700797327525304073880349249)
def q11EdgeS003G036082P06LogP6 : Rat := ((989039985717127492424479197025300911154581015641386525982360027282460417330735101551434370038910398922640145360680361793138561 : Rat) / 2200160139175973486738871592473967252105662978907929672174189586915966237807213467327666110599173927762752678105814523933390240314919336773398401)
theorem q11EdgeS003G036082P06LogH6_exact : hsum (q11EdgeS003G036082P06LogY ^ 2) 6 0 = q11EdgeS003G036082P06LogH6 := by
  have hBridge1 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hInt2 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31593748319 : Int) * (-31593748319 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1067917879457 * 1067917879457 := rfl
  have hBridge6 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06LogY ^ 2) = (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) := pow_two q11EdgeS003G036082P06LogY
  have hBridge8 : (q11EdgeS003G036082P06LogY ^ 2) = N3.frac (998164932844315325761) (1140448597263935582614849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G036082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G036082P06LogH5_exact : hsum (q11EdgeS003G036082P06LogY ^ 2) 5 1 = q11EdgeS003G036082P06LogH5 := by
  have hBridge1 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hInt2 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31593748319 : Int) * (-31593748319 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1067917879457 * 1067917879457 := rfl
  have hBridge6 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06LogY ^ 2) = (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) := pow_two q11EdgeS003G036082P06LogY
  have hBridge8 : (q11EdgeS003G036082P06LogY ^ 2) = N3.frac (998164932844315325761) (1140448597263935582614849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (998164932844315325761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1140448597263935582614849 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH6)) = q11EdgeS003G036082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P06LogY ^ 2) 5 0 q11EdgeS003G036082P06LogH6 q11EdgeS003G036082P06LogH5 q11EdgeS003G036082P06LogH6_exact hBridge32
theorem q11EdgeS003G036082P06LogH4_exact : hsum (q11EdgeS003G036082P06LogY ^ 2) 4 2 = q11EdgeS003G036082P06LogH4 := by
  have hBridge1 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hInt2 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31593748319 : Int) * (-31593748319 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1067917879457 * 1067917879457 := rfl
  have hBridge6 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06LogY ^ 2) = (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) := pow_two q11EdgeS003G036082P06LogY
  have hBridge8 : (q11EdgeS003G036082P06LogY ^ 2) = N3.frac (998164932844315325761) (1140448597263935582614849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P06LogH4 = N3.frac (12553918054298890246695188) (112904411129129622678870051) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (12544934569903291408763339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (998164932844315325761 : Int) * (1 : Int) * (12544934569903291408763339 : Int) = (998164932844315325761 : Int) * 1140448597263935582614849 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH5) = N3.frac (998164932844315325761) (12544934569903291408763339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12544934569903291408763339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (112904411129129622678870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 12544934569903291408763339 + (998164932844315325761 : Int) * 9) * (112904411129129622678870051 : Int) = (12553918054298890246695188 : Int) * 9 * 12544934569903291408763339 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH5)) = N3.frac (12553918054298890246695188) (112904411129129622678870051) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (112904411129129622678870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (112904411129129622678870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12553918054298890246695188 : Int) * 112904411129129622678870051 = (12553918054298890246695188 : Int) * 112904411129129622678870051 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH5)) = q11EdgeS003G036082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P06LogY ^ 2) 4 1 q11EdgeS003G036082P06LogH5 q11EdgeS003G036082P06LogH4 q11EdgeS003G036082P06LogH5_exact hBridge32
theorem q11EdgeS003G036082P06LogH3_exact : hsum (q11EdgeS003G036082P06LogY ^ 2) 3 3 = q11EdgeS003G036082P06LogH3 := by
  have hBridge1 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hInt2 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31593748319 : Int) * (-31593748319 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1067917879457 * 1067917879457 := rfl
  have hBridge6 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06LogY ^ 2) = (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) := pow_two q11EdgeS003G036082P06LogY
  have hBridge8 : (q11EdgeS003G036082P06LogY ^ 2) = N3.frac (998164932844315325761) (1140448597263935582614849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P06LogH3 = N3.frac (128849393462527771572926521228309557532704491953775) (901331741079885888824869997212534426712746777911093) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P06LogH4 = N3.frac (12553918054298890246695188) (112904411129129622678870051) := rfl
  have hInt19 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (112904411129129622678870051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (128761677297126555546409999601790632387535253987299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (998164932844315325761 : Int) * (12553918054298890246695188 : Int) * (128761677297126555546409999601790632387535253987299 : Int) = (12530880771602289502360232359846449309891138068 : Int) * 1140448597263935582614849 * 112904411129129622678870051 := rfl
  have hBridge23 : ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH4) = N3.frac (12530880771602289502360232359846449309891138068) (128761677297126555546409999601790632387535253987299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (128761677297126555546409999601790632387535253987299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (901331741079885888824869997212534426712746777911093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 128761677297126555546409999601790632387535253987299 + (12530880771602289502360232359846449309891138068 : Int) * 7) * (901331741079885888824869997212534426712746777911093 : Int) = (128849393462527771572926521228309557532704491953775 : Int) * 7 * 128761677297126555546409999601790632387535253987299 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH4)) = N3.frac (128849393462527771572926521228309557532704491953775) (901331741079885888824869997212534426712746777911093) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (901331741079885888824869997212534426712746777911093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (901331741079885888824869997212534426712746777911093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128849393462527771572926521228309557532704491953775 : Int) * 901331741079885888824869997212534426712746777911093 = (128849393462527771572926521228309557532704491953775 : Int) * 901331741079885888824869997212534426712746777911093 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH4)) = q11EdgeS003G036082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P06LogY ^ 2) 3 2 q11EdgeS003G036082P06LogH4 q11EdgeS003G036082P06LogH3 q11EdgeS003G036082P06LogH4_exact hBridge32
theorem q11EdgeS003G036082P06LogH2_exact : hsum (q11EdgeS003G036082P06LogY ^ 2) 2 4 = q11EdgeS003G036082P06LogH2 := by
  have hBridge1 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hInt2 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31593748319 : Int) * (-31593748319 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1067917879457 * 1067917879457 := rfl
  have hBridge6 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06LogY ^ 2) = (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) := pow_two q11EdgeS003G036082P06LogY
  have hBridge8 : (q11EdgeS003G036082P06LogY ^ 2) = N3.frac (998164932844315325761) (1140448597263935582614849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P06LogH2 = N3.frac (146937940644982774145424998989537100070143631867874985376540530939339586976) (734230371274297603601140626614453511003901806721836678545011227759274014255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P06LogH3 = N3.frac (128849393462527771572926521228309557532704491953775) (901331741079885888824869997212534426712746777911093) := rfl
  have hInt19 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (901331741079885888824869997212534426712746777911093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146846074254859520720228125322890702200780361344367335709002245551854802851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (998164932844315325761 : Int) * (128849393462527771572926521228309557532704491953775 : Int) * (146846074254859520720228125322890702200780361344367335709002245551854802851 : Int) = (18373278024650685039374733329279573872654104701529933507657077496956825 : Int) * 1140448597263935582614849 * 901331741079885888824869997212534426712746777911093 := rfl
  have hBridge23 : ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH3) = N3.frac (18373278024650685039374733329279573872654104701529933507657077496956825) (146846074254859520720228125322890702200780361344367335709002245551854802851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146846074254859520720228125322890702200780361344367335709002245551854802851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (734230371274297603601140626614453511003901806721836678545011227759274014255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 146846074254859520720228125322890702200780361344367335709002245551854802851 + (18373278024650685039374733329279573872654104701529933507657077496956825 : Int) * 5) * (734230371274297603601140626614453511003901806721836678545011227759274014255 : Int) = (146937940644982774145424998989537100070143631867874985376540530939339586976 : Int) * 5 * 146846074254859520720228125322890702200780361344367335709002245551854802851 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH3)) = N3.frac (146937940644982774145424998989537100070143631867874985376540530939339586976) (734230371274297603601140626614453511003901806721836678545011227759274014255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (734230371274297603601140626614453511003901806721836678545011227759274014255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (734230371274297603601140626614453511003901806721836678545011227759274014255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (146937940644982774145424998989537100070143631867874985376540530939339586976 : Int) * 734230371274297603601140626614453511003901806721836678545011227759274014255 = (146937940644982774145424998989537100070143631867874985376540530939339586976 : Int) * 734230371274297603601140626614453511003901806721836678545011227759274014255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH3)) = q11EdgeS003G036082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P06LogY ^ 2) 2 3 q11EdgeS003G036082P06LogH3 q11EdgeS003G036082P06LogH2 q11EdgeS003G036082P06LogH3_exact hBridge32
theorem q11EdgeS003G036082P06LogH1_exact : hsum (q11EdgeS003G036082P06LogY ^ 2) 1 5 = q11EdgeS003G036082P06LogH1 := by
  have hBridge1 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hInt2 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31593748319 : Int) * (-31593748319 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1067917879457 * 1067917879457 := rfl
  have hBridge6 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06LogY ^ 2) = (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) := pow_two q11EdgeS003G036082P06LogY
  have hBridge8 : (q11EdgeS003G036082P06LogY ^ 2) = N3.frac (998164932844315325761) (1140448597263935582614849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P06LogH1 = N3.frac (279264000629106622889845560088116093021949991950580670285925311392366165010443709348817041233112901) (837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P06LogH2 = N3.frac (146937940644982774145424998989537100070143631867874985376540530939339586976) (734230371274297603601140626614453511003901806721836678545011227759274014255) := rfl
  have hInt19 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (734230371274297603601140626614453511003901806721836678545011227759274014255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (998164932844315325761 : Int) * (146937940644982774145424998989537100070143631867874985376540530939339586976 : Int) * (837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495 : Int) = (146668299656181222118358615630319364612636226009949044253460102649326724586075528339844632888736 : Int) * 1140448597263935582614849 * 734230371274297603601140626614453511003901806721836678545011227759274014255 := rfl
  have hBridge23 : ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH2) = N3.frac (146668299656181222118358615630319364612636226009949044253460102649326724586075528339844632888736) (837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495 + (146668299656181222118358615630319364612636226009949044253460102649326724586075528339844632888736 : Int) * 3) * (837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495 : Int) = (279264000629106622889845560088116093021949991950580670285925311392366165010443709348817041233112901 : Int) * 3 * 837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH2)) = N3.frac (279264000629106622889845560088116093021949991950580670285925311392366165010443709348817041233112901) (837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (279264000629106622889845560088116093021949991950580670285925311392366165010443709348817041233112901 : Int) * 837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495 = (279264000629106622889845560088116093021949991950580670285925311392366165010443709348817041233112901 : Int) * 837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH2)) = q11EdgeS003G036082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P06LogY ^ 2) 1 4 q11EdgeS003G036082P06LogH2 q11EdgeS003G036082P06LogH1 q11EdgeS003G036082P06LogH2_exact hBridge32
theorem q11EdgeS003G036082P06LogH0_exact : hsum (q11EdgeS003G036082P06LogY ^ 2) 0 6 = q11EdgeS003G036082P06LogH0 := by
  have hBridge1 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hInt2 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-31593748319 : Int) * (-31593748319 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1067917879457 * 1067917879457 := rfl
  have hBridge6 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06LogY ^ 2) = (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) := pow_two q11EdgeS003G036082P06LogY
  have hBridge8 : (q11EdgeS003G036082P06LogY ^ 2) = N3.frac (998164932844315325761) (1140448597263935582614849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G036082P06LogH0 = N3.frac (955235661913954268166919350079794415297690551167875185593359415641630255335533662889866758750640785673448737136718679620916) (954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G036082P06LogH1 = N3.frac (279264000629106622889845560088116093021949991950580670285925311392366165010443709348817041233112901) (837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495) := rfl
  have hInt19 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (998164932844315325761 : Int) * (279264000629106622889845560088116093021949991950580670285925311392366165010443709348817041233112901 : Int) * (954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255 : Int) = (278751532433787045122076604219498847284137627167366188493670905448610760718311327531376786668890996323711620147906742661 : Int) * 1140448597263935582614849 * 837351996988351325003181604417457320972012067173712163725015553869150514857572901461431589800672495 := rfl
  have hBridge23 : ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH1) = N3.frac (278751532433787045122076604219498847284137627167366188493670905448610760718311327531376786668890996323711620147906742661) (954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255 + (278751532433787045122076604219498847284137627167366188493670905448610760718311327531376786668890996323711620147906742661 : Int) * 1) * (954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255 : Int) = (955235661913954268166919350079794415297690551167875185593359415641630255335533662889866758750640785673448737136718679620916 : Int) * 1 * 954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH1)) = N3.frac (955235661913954268166919350079794415297690551167875185593359415641630255335533662889866758750640785673448737136718679620916) (954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (955235661913954268166919350079794415297690551167875185593359415641630255335533662889866758750640785673448737136718679620916 : Int) * 954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255 = (955235661913954268166919350079794415297690551167875185593359415641630255335533662889866758750640785673448737136718679620916 : Int) * 954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G036082P06LogY ^ 2) * q11EdgeS003G036082P06LogH1)) = q11EdgeS003G036082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G036082P06LogY ^ 2) 0 5 q11EdgeS003G036082P06LogH1 q11EdgeS003G036082P06LogH0 q11EdgeS003G036082P06LogH1_exact hBridge32
theorem q11EdgeS003G036082P06LogP0_exact : (q11EdgeS003G036082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P06LogP0 := by
  have hBridge1 : q11EdgeS003G036082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G036082P06LogP1_exact : (q11EdgeS003G036082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P06LogP1 := by
  have hBridge1 : q11EdgeS003G036082P06LogP1 = N3.frac (998164932844315325761) (1140448597263935582614849) := rfl
  have hBridge2 : q11EdgeS003G036082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hInt4 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31593748319 : Int) * (-31593748319 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1067917879457 * 1067917879457 := rfl
  have hBridge8 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P06LogY ^ 2) = (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) := pow_two q11EdgeS003G036082P06LogY
  have hBridge10 : (q11EdgeS003G036082P06LogY ^ 2) = N3.frac (998164932844315325761) (1140448597263935582614849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (998164932844315325761 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1 * 1140448597263935582614849 := rfl
  have hBridge15 : (q11EdgeS003G036082P06LogP0 * (q11EdgeS003G036082P06LogY ^ 2)) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (998164932844315325761 : Int) * 1140448597263935582614849 = (998164932844315325761 : Int) * 1140448597263935582614849 := rfl
  have hBridge19 : (q11EdgeS003G036082P06LogP0 * (q11EdgeS003G036082P06LogY ^ 2)) = q11EdgeS003G036082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P06LogY ^ 2) 0 q11EdgeS003G036082P06LogP0 q11EdgeS003G036082P06LogP1 q11EdgeS003G036082P06LogP0_exact hBridge19
theorem q11EdgeS003G036082P06LogP2_exact : (q11EdgeS003G036082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P06LogP2 := by
  have hBridge1 : q11EdgeS003G036082P06LogP2 = N3.frac (996333233160096524162441195818903550229121) (1300623003001278338852626258603945781692275292801) := rfl
  have hBridge2 : q11EdgeS003G036082P06LogP1 = N3.frac (998164932844315325761) (1140448597263935582614849) := rfl
  have hBridge3 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hInt4 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31593748319 : Int) * (-31593748319 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1067917879457 * 1067917879457 := rfl
  have hBridge8 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P06LogY ^ 2) = (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) := pow_two q11EdgeS003G036082P06LogY
  have hBridge10 : (q11EdgeS003G036082P06LogY ^ 2) = N3.frac (998164932844315325761) (1140448597263935582614849) := hBridge9.trans hBridge8
  have hInt11 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1300623003001278338852626258603945781692275292801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (998164932844315325761 : Int) * (998164932844315325761 : Int) * (1300623003001278338852626258603945781692275292801 : Int) = (996333233160096524162441195818903550229121 : Int) * 1140448597263935582614849 * 1140448597263935582614849 := rfl
  have hBridge15 : (q11EdgeS003G036082P06LogP1 * (q11EdgeS003G036082P06LogY ^ 2)) = N3.frac (996333233160096524162441195818903550229121) (1300623003001278338852626258603945781692275292801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1300623003001278338852626258603945781692275292801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1300623003001278338852626258603945781692275292801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (996333233160096524162441195818903550229121 : Int) * 1300623003001278338852626258603945781692275292801 = (996333233160096524162441195818903550229121 : Int) * 1300623003001278338852626258603945781692275292801 := rfl
  have hBridge19 : (q11EdgeS003G036082P06LogP1 * (q11EdgeS003G036082P06LogY ^ 2)) = q11EdgeS003G036082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P06LogY ^ 2) 1 q11EdgeS003G036082P06LogP1 q11EdgeS003G036082P06LogP2 q11EdgeS003G036082P06LogP1_exact hBridge19
theorem q11EdgeS003G036082P06LogP3_exact : (q11EdgeS003G036082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P06LogP3 := by
  have hBridge1 : q11EdgeS003G036082P06LogP3 = N3.frac (994504894767807310476116737442989892457853089558311723303686081) (1483293679342015360810385104271623254553336983276437734434366116685402049) := rfl
  have hBridge2 : q11EdgeS003G036082P06LogP2 = N3.frac (996333233160096524162441195818903550229121) (1300623003001278338852626258603945781692275292801) := rfl
  have hBridge3 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hInt4 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31593748319 : Int) * (-31593748319 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1067917879457 * 1067917879457 := rfl
  have hBridge8 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P06LogY ^ 2) = (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) := pow_two q11EdgeS003G036082P06LogY
  have hBridge10 : (q11EdgeS003G036082P06LogY ^ 2) = N3.frac (998164932844315325761) (1140448597263935582614849) := hBridge9.trans hBridge8
  have hInt11 : (1300623003001278338852626258603945781692275292801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1483293679342015360810385104271623254553336983276437734434366116685402049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (996333233160096524162441195818903550229121 : Int) * (998164932844315325761 : Int) * (1483293679342015360810385104271623254553336983276437734434366116685402049 : Int) = (994504894767807310476116737442989892457853089558311723303686081 : Int) * 1300623003001278338852626258603945781692275292801 * 1140448597263935582614849 := rfl
  have hBridge15 : (q11EdgeS003G036082P06LogP2 * (q11EdgeS003G036082P06LogY ^ 2)) = N3.frac (994504894767807310476116737442989892457853089558311723303686081) (1483293679342015360810385104271623254553336983276437734434366116685402049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1483293679342015360810385104271623254553336983276437734434366116685402049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1483293679342015360810385104271623254553336983276437734434366116685402049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (994504894767807310476116737442989892457853089558311723303686081 : Int) * 1483293679342015360810385104271623254553336983276437734434366116685402049 = (994504894767807310476116737442989892457853089558311723303686081 : Int) * 1483293679342015360810385104271623254553336983276437734434366116685402049 := rfl
  have hBridge19 : (q11EdgeS003G036082P06LogP2 * (q11EdgeS003G036082P06LogY ^ 2)) = q11EdgeS003G036082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P06LogY ^ 2) 2 q11EdgeS003G036082P06LogP2 q11EdgeS003G036082P06LogP3 q11EdgeS003G036082P06LogP2_exact hBridge19
theorem q11EdgeS003G036082P06LogP4_exact : (q11EdgeS003G036082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P06LogP4 := by
  have hBridge1 : q11EdgeS003G036082P06LogP4 = N3.frac (992679911499251264047286204654163631066322759221344719599332902657048500611596432641) (1691620195936063282834710311954459234286893064997398310555586977513435383550652326184710282425601) := rfl
  have hBridge2 : q11EdgeS003G036082P06LogP3 = N3.frac (994504894767807310476116737442989892457853089558311723303686081) (1483293679342015360810385104271623254553336983276437734434366116685402049) := rfl
  have hBridge3 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hInt4 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31593748319 : Int) * (-31593748319 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1067917879457 * 1067917879457 := rfl
  have hBridge8 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P06LogY ^ 2) = (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) := pow_two q11EdgeS003G036082P06LogY
  have hBridge10 : (q11EdgeS003G036082P06LogY ^ 2) = N3.frac (998164932844315325761) (1140448597263935582614849) := hBridge9.trans hBridge8
  have hInt11 : (1483293679342015360810385104271623254553336983276437734434366116685402049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1691620195936063282834710311954459234286893064997398310555586977513435383550652326184710282425601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (994504894767807310476116737442989892457853089558311723303686081 : Int) * (998164932844315325761 : Int) * (1691620195936063282834710311954459234286893064997398310555586977513435383550652326184710282425601 : Int) = (992679911499251264047286204654163631066322759221344719599332902657048500611596432641 : Int) * 1483293679342015360810385104271623254553336983276437734434366116685402049 * 1140448597263935582614849 := rfl
  have hBridge15 : (q11EdgeS003G036082P06LogP3 * (q11EdgeS003G036082P06LogY ^ 2)) = N3.frac (992679911499251264047286204654163631066322759221344719599332902657048500611596432641) (1691620195936063282834710311954459234286893064997398310555586977513435383550652326184710282425601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1691620195936063282834710311954459234286893064997398310555586977513435383550652326184710282425601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1691620195936063282834710311954459234286893064997398310555586977513435383550652326184710282425601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (992679911499251264047286204654163631066322759221344719599332902657048500611596432641 : Int) * 1691620195936063282834710311954459234286893064997398310555586977513435383550652326184710282425601 = (992679911499251264047286204654163631066322759221344719599332902657048500611596432641 : Int) * 1691620195936063282834710311954459234286893064997398310555586977513435383550652326184710282425601 := rfl
  have hBridge19 : (q11EdgeS003G036082P06LogP3 * (q11EdgeS003G036082P06LogY ^ 2)) = q11EdgeS003G036082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P06LogY ^ 2) 3 q11EdgeS003G036082P06LogP3 q11EdgeS003G036082P06LogP4 q11EdgeS003G036082P06LogP3_exact hBridge19
theorem q11EdgeS003G036082P06LogP5_exact : (q11EdgeS003G036082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P06LogP5 := by
  have hBridge1 : q11EdgeS003G036082P06LogP5 = N3.frac (990858277197551018882564460164836803510770624956986845235765227659023397038847718855202995171551408564801) (1929205879558627234589489441364797811010922047556985493747203524719558877928919902146132084775700797327525304073880349249) := rfl
  have hBridge2 : q11EdgeS003G036082P06LogP4 = N3.frac (992679911499251264047286204654163631066322759221344719599332902657048500611596432641) (1691620195936063282834710311954459234286893064997398310555586977513435383550652326184710282425601) := rfl
  have hBridge3 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hInt4 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31593748319 : Int) * (-31593748319 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1067917879457 * 1067917879457 := rfl
  have hBridge8 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P06LogY ^ 2) = (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) := pow_two q11EdgeS003G036082P06LogY
  have hBridge10 : (q11EdgeS003G036082P06LogY ^ 2) = N3.frac (998164932844315325761) (1140448597263935582614849) := hBridge9.trans hBridge8
  have hInt11 : (1691620195936063282834710311954459234286893064997398310555586977513435383550652326184710282425601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1929205879558627234589489441364797811010922047556985493747203524719558877928919902146132084775700797327525304073880349249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (992679911499251264047286204654163631066322759221344719599332902657048500611596432641 : Int) * (998164932844315325761 : Int) * (1929205879558627234589489441364797811010922047556985493747203524719558877928919902146132084775700797327525304073880349249 : Int) = (990858277197551018882564460164836803510770624956986845235765227659023397038847718855202995171551408564801 : Int) * 1691620195936063282834710311954459234286893064997398310555586977513435383550652326184710282425601 * 1140448597263935582614849 := rfl
  have hBridge15 : (q11EdgeS003G036082P06LogP4 * (q11EdgeS003G036082P06LogY ^ 2)) = N3.frac (990858277197551018882564460164836803510770624956986845235765227659023397038847718855202995171551408564801) (1929205879558627234589489441364797811010922047556985493747203524719558877928919902146132084775700797327525304073880349249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1929205879558627234589489441364797811010922047556985493747203524719558877928919902146132084775700797327525304073880349249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1929205879558627234589489441364797811010922047556985493747203524719558877928919902146132084775700797327525304073880349249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (990858277197551018882564460164836803510770624956986845235765227659023397038847718855202995171551408564801 : Int) * 1929205879558627234589489441364797811010922047556985493747203524719558877928919902146132084775700797327525304073880349249 = (990858277197551018882564460164836803510770624956986845235765227659023397038847718855202995171551408564801 : Int) * 1929205879558627234589489441364797811010922047556985493747203524719558877928919902146132084775700797327525304073880349249 := rfl
  have hBridge19 : (q11EdgeS003G036082P06LogP4 * (q11EdgeS003G036082P06LogY ^ 2)) = q11EdgeS003G036082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P06LogY ^ 2) 4 q11EdgeS003G036082P06LogP4 q11EdgeS003G036082P06LogP5 q11EdgeS003G036082P06LogP4_exact hBridge19
theorem q11EdgeS003G036082P06LogP6_exact : (q11EdgeS003G036082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P06LogP6 := by
  have hBridge1 : q11EdgeS003G036082P06LogP6 = N3.frac (989039985717127492424479197025300911154581015641386525982360027282460417330735101551434370038910398922640145360680361793138561) (2200160139175973486738871592473967252105662978907929672174189586915966237807213467327666110599173927762752678105814523933390240314919336773398401) := rfl
  have hBridge2 : q11EdgeS003G036082P06LogP5 = N3.frac (990858277197551018882564460164836803510770624956986845235765227659023397038847718855202995171551408564801) (1929205879558627234589489441364797811010922047556985493747203524719558877928919902146132084775700797327525304073880349249) := rfl
  have hBridge3 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hInt4 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-31593748319 : Int) * (-31593748319 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1067917879457 * 1067917879457 := rfl
  have hBridge8 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P06LogY ^ 2) = (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) := pow_two q11EdgeS003G036082P06LogY
  have hBridge10 : (q11EdgeS003G036082P06LogY ^ 2) = N3.frac (998164932844315325761) (1140448597263935582614849) := hBridge9.trans hBridge8
  have hInt11 : (1929205879558627234589489441364797811010922047556985493747203524719558877928919902146132084775700797327525304073880349249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2200160139175973486738871592473967252105662978907929672174189586915966237807213467327666110599173927762752678105814523933390240314919336773398401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (990858277197551018882564460164836803510770624956986845235765227659023397038847718855202995171551408564801 : Int) * (998164932844315325761 : Int) * (2200160139175973486738871592473967252105662978907929672174189586915966237807213467327666110599173927762752678105814523933390240314919336773398401 : Int) = (989039985717127492424479197025300911154581015641386525982360027282460417330735101551434370038910398922640145360680361793138561 : Int) * 1929205879558627234589489441364797811010922047556985493747203524719558877928919902146132084775700797327525304073880349249 * 1140448597263935582614849 := rfl
  have hBridge15 : (q11EdgeS003G036082P06LogP5 * (q11EdgeS003G036082P06LogY ^ 2)) = N3.frac (989039985717127492424479197025300911154581015641386525982360027282460417330735101551434370038910398922640145360680361793138561) (2200160139175973486738871592473967252105662978907929672174189586915966237807213467327666110599173927762752678105814523933390240314919336773398401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2200160139175973486738871592473967252105662978907929672174189586915966237807213467327666110599173927762752678105814523933390240314919336773398401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2200160139175973486738871592473967252105662978907929672174189586915966237807213467327666110599173927762752678105814523933390240314919336773398401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (989039985717127492424479197025300911154581015641386525982360027282460417330735101551434370038910398922640145360680361793138561 : Int) * 2200160139175973486738871592473967252105662978907929672174189586915966237807213467327666110599173927762752678105814523933390240314919336773398401 = (989039985717127492424479197025300911154581015641386525982360027282460417330735101551434370038910398922640145360680361793138561 : Int) * 2200160139175973486738871592473967252105662978907929672174189586915966237807213467327666110599173927762752678105814523933390240314919336773398401 := rfl
  have hBridge19 : (q11EdgeS003G036082P06LogP5 * (q11EdgeS003G036082P06LogY ^ 2)) = q11EdgeS003G036082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P06LogY ^ 2) 5 q11EdgeS003G036082P06LogP5 q11EdgeS003G036082P06LogP6 q11EdgeS003G036082P06LogP5_exact hBridge19
def q11EdgeS003G036082P06LogPositive : QI := ⟨((21782735363 : Rat) / 34359738368), ((348523765809 : Rat) / 549755813888)⟩
theorem q11EdgeS003G036082P06LogPositive_exact : logPos q11EdgeS003G036082P06LogArgument q11EdgeS003G036082P06LogK = q11EdgeS003G036082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G036082P06LogArgument q11EdgeS003G036082P06LogK q11EdgeS003G036082P06LogDown q11EdgeS003G036082P06LogUp q11EdgeS003G036082P06LogY q11EdgeS003G036082P06LogH0 q11EdgeS003G036082P06LogP6 q11EdgeS003G036082P06LogPositive
    q11EdgeS003G036082P06LogDown_exact q11EdgeS003G036082P06LogUp_exact q11EdgeS003G036082P06LogY_exact q11EdgeS003G036082P06LogH0_exact q11EdgeS003G036082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P06LogDown = N3.frac (518162065569) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G036082P06LogUp = N3.frac (1036324131139) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G036082P06LogY = N3.frac (-31593748319) (1067917879457) := rfl
  have hBridge7 : q11EdgeS003G036082P06LogH0 = N3.frac (955235661913954268166919350079794415297690551167875185593359415641630255335533662889866758750640785673448737136718679620916) (954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255) := rfl
  have hBridge8 : q11EdgeS003G036082P06LogP6 = N3.frac (989039985717127492424479197025300911154581015641386525982360027282460417330735101551434370038910398922640145360680361793138561) (2200160139175973486738871592473967252105662978907929672174189586915966237807213467327666110599173927762752678105814523933390240314919336773398401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (518162065569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 518162065568 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G036082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1067917879457 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1067917879456 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-31593748319 : Int) * 1 < (0 : Int) * 1067917879457 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 31593748318 rfl
  have hBridge16 : q11EdgeS003G036082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G036082P06LogY) = N3.frac (31593748319) (1067917879457) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-31593748319) (1067917879457))
  have hInt18 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1019815558707441741039004144830680277059657962654225305645662741866442161777503678627779153057606989736741902934923275786609648026507535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-31593748319 : Int) * (955235661913954268166919350079794415297690551167875185593359415641630255335533662889866758750640785673448737136718679620916 : Int) * (1019815558707441741039004144830680277059657962654225305645662741866442161777503678627779153057606989736741902934923275786609648026507535 : Int) = (-30179475087842844982541483427992077324176998735542240131642012055490578185926557442894640591412035862543360321845878657449214432240204 : Int) * 1067917879457 * 954956910381520481121797273475574916450406413540707819404865744736181644574815351562335381963971894677125025516570772878255 := rfl
  have hBridge22 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogH0) = N3.frac (-30179475087842844982541483427992077324176998735542240131642012055490578185926557442894640591412035862543360321845878657449214432240204) (1019815558707441741039004144830680277059657962654225305645662741866442161777503678627779153057606989736741902934923275786609648026507535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1019815558707441741039004144830680277059657962654225305645662741866442161777503678627779153057606989736741902934923275786609648026507535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1019815558707441741039004144830680277059657962654225305645662741866442161777503678627779153057606989736741902934923275786609648026507535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-30179475087842844982541483427992077324176998735542240131642012055490578185926557442894640591412035862543360321845878657449214432240204 : Int) * (1019815558707441741039004144830680277059657962654225305645662741866442161777503678627779153057606989736741902934923275786609648026507535 : Int) = (-60358950175685689965082966855984154648353997471084480263284024110981156371853114885789281182824071725086720643691757314898428864480408 : Int) * 1 * 1019815558707441741039004144830680277059657962654225305645662741866442161777503678627779153057606989736741902934923275786609648026507535 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogH0)) = N3.frac (-60358950175685689965082966855984154648353997471084480263284024110981156371853114885789281182824071725086720643691757314898428864480408) (1019815558707441741039004144830680277059657962654225305645662741866442161777503678627779153057606989736741902934923275786609648026507535) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2200160139175973486738871592473967252105662978907929672174189586915966237807213467327666110599173927762752678105814523933390240314919336773398401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2349590350294623597321830261327815788344740926536465973150349722386789457135285587606693545419992652632320540191909157860698080153968290007052460923354548257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (31593748319 : Int) * (989039985717127492424479197025300911154581015641386525982360027282460417330735101551434370038910398922640145360680361793138561 : Int) * (2349590350294623597321830261327815788344740926536465973150349722386789457135285587606693545419992652632320540191909157860698080153968290007052460923354548257 : Int) = (31247480386174280723294574865468570462259212312069368262084436935608027948226950581674923920455649380553781503530910829098283237327828959 : Int) * 1067917879457 * 2200160139175973486738871592473967252105662978907929672174189586915966237807213467327666110599173927762752678105814523933390240314919336773398401 := rfl
  have hBridge32 : ((-q11EdgeS003G036082P06LogY) * q11EdgeS003G036082P06LogP6) = N3.frac (31247480386174280723294574865468570462259212312069368262084436935608027948226950581674923920455649380553781503530910829098283237327828959) (2349590350294623597321830261327815788344740926536465973150349722386789457135285587606693545419992652632320540191909157860698080153968290007052460923354548257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1067917879457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-31593748319 : Int) * (-31593748319 : Int) * (1140448597263935582614849 : Int) = (998164932844315325761 : Int) * 1067917879457 * 1067917879457 := rfl
  have hBridge37 : (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) = N3.frac (998164932844315325761) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G036082P06LogY ^ 2) = (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogY) := pow_two q11EdgeS003G036082P06LogY
  have hBridge39 : (q11EdgeS003G036082P06LogY ^ 2) = N3.frac (998164932844315325761) (1140448597263935582614849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1140448597263935582614849 - (998164932844315325761 : Int) * 1) * (1140448597263935582614849 : Int) = (1139450432331091267289088 : Int) * 1 * 1140448597263935582614849 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G036082P06LogY ^ 2)) = N3.frac (1139450432331091267289088) (1140448597263935582614849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2349590350294623597321830261327815788344740926536465973150349722386789457135285587606693545419992652632320540191909157860698080153968290007052460923354548257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1140448597263935582614849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2347533897509430058940003253094981626895418220086872283878244425461598834258864818868345090646568909032176908264266175809368711965256703347727190458351222784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1139450432331091267289088 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (31247480386174280723294574865468570462259212312069368262084436935608027948226950581674923920455649380553781503530910829098283237327828959 : Int) * 1140448597263935582614849 * (2347533897509430058940003253094981626895418220086872283878244425461598834258864818868345090646568909032176908264266175809368711965256703347727190458351222784 : Int) = (31247480386174280723294574865468570462259212312069368262084436935608027948226950581674923920455649380553781503530910829098283237327828959 : Int) * 2349590350294623597321830261327815788344740926536465973150349722386789457135285587606693545419992652632320540191909157860698080153968290007052460923354548257 * (1139450432331091267289088 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G036082P06LogY) * q11EdgeS003G036082P06LogP6) / ((1 : Rat) - (q11EdgeS003G036082P06LogY ^ 2))) = N3.frac (31247480386174280723294574865468570462259212312069368262084436935608027948226950581674923920455649380553781503530910829098283237327828959) (2347533897509430058940003253094981626895418220086872283878244425461598834258864818868345090646568909032176908264266175809368711965256703347727190458351222784) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2347533897509430058940003253094981626895418220086872283878244425461598834258864818868345090646568909032176908264266175809368711965256703347727190458351222784 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1173766948754715029470001626547490813447709110043436141939122212730799417129432409434172545323284454516088454132133087904684355982628351673863595229175611392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (31247480386174280723294574865468570462259212312069368262084436935608027948226950581674923920455649380553781503530910829098283237327828959 : Int) * (1173766948754715029470001626547490813447709110043436141939122212730799417129432409434172545323284454516088454132133087904684355982628351673863595229175611392 : Int) = (31247480386174280723294574865468570462259212312069368262084436935608027948226950581674923920455649380553781503530910829098283237327828959 : Int) * 1 * 2347533897509430058940003253094981626895418220086872283878244425461598834258864818868345090646568909032176908264266175809368711965256703347727190458351222784 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G036082P06LogY) * q11EdgeS003G036082P06LogP6) / ((1 : Rat) - (q11EdgeS003G036082P06LogY ^ 2)))) = N3.frac (31247480386174280723294574865468570462259212312069368262084436935608027948226950581674923920455649380553781503530910829098283237327828959) (1173766948754715029470001626547490813447709110043436141939122212730799417129432409434172545323284454516088454132133087904684355982628351673863595229175611392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G036082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G036082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G036082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G036082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((1036324131139 : Int) * 549755813888 - (518162065569 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G036082P06LogUp - q11EdgeS003G036082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1036324131138 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (518162065569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (1036324131138 : Int) = (1 : Int) * 1099511627776 * (518162065569 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G036082P06LogUp - q11EdgeS003G036082P06LogDown) / q11EdgeS003G036082P06LogDown) = N3.frac (1) (1036324131138) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1019815558707441741039004144830680277059657962654225305645662741866442161777503678627779153057606989736741902934923275786609648026507535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1173766948754715029470001626547490813447709110043436141939122212730799417129432409434172545323284454516088454132133087904684355982628351673863595229175611392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (64557182181509326620850089460111994739624001052388987806651721700193967942118782518879489992780644998384864977267319834757639579044559342062497737604658626560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-60358950175685689965082966855984154648353997471084480263284024110981156371853114885789281182824071725086720643691757314898428864480408 : Int) * 1173766948754715029470001626547490813447709110043436141939122212730799417129432409434172545323284454516088454132133087904684355982628351673863595229175611392 - (31247480386174280723294574865468570462259212312069368262084436935608027948226950581674923920455649380553781503530910829098283237327828959 : Int) * 1019815558707441741039004144830680277059657962654225305645662741866442161777503678627779153057606989736741902934923275786609648026507535) * (64557182181509326620850089460111994739624001052388987806651721700193967942118782518879489992780644998384864977267319834757639579044559342062497737604658626560 : Int) = (-3820890659596436481320752941939027484020894702282123060462810669790702250297040477882637014007880403386153112239281505761402659918826311091283499440355492073 : Int) * 1019815558707441741039004144830680277059657962654225305645662741866442161777503678627779153057606989736741902934923275786609648026507535 * 1173766948754715029470001626547490813447709110043436141939122212730799417129432409434172545323284454516088454132133087904684355982628351673863595229175611392 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P06LogY) * q11EdgeS003G036082P06LogP6) / ((1 : Rat) - (q11EdgeS003G036082P06LogY ^ 2))))) = N3.frac (-3820890659596436481320752941939027484020894702282123060462810669790702250297040477882637014007880403386153112239281505761402659918826311091283499440355492073) (64557182181509326620850089460111994739624001052388987806651721700193967942118782518879489992780644998384864977267319834757639579044559342062497737604658626560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G036082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (64557182181509326620850089460111994739624001052388987806651721700193967942118782518879489992780644998384864977267319834757639579044559342062497737604658626560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (6156652658606465017399796434413146470987701516379259853997394723910710138522985698593091010358871936644064424254161818958057363419013914304971479187456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3820890659596436481320752941939027484020894702282123060462810669790702250297040477882637014007880403386153112239281505761402659918826311091283499440355492073 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 64557182181509326620850089460111994739624001052388987806651721700193967942118782518879489992780644998384864977267319834757639579044559342062497737604658626560) * (6156652658606465017399796434413146470987701516379259853997394723910710138522985698593091010358871936644064424254161818958057363419013914304971479187456000000000000000000000 : Int) = (3903077903214597011693505737387518171333204008240716335324449622467288070675266412580362192003970213314832111479165270691360213637157907151666984668569262354339614092807527 : Int) * 64557182181509326620850089460111994739624001052388987806651721700193967942118782518879489992780644998384864977267319834757639579044559342062497737604658626560 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P06LogY) * q11EdgeS003G036082P06LogP6) / ((1 : Rat) - (q11EdgeS003G036082P06LogY ^ 2))))) + ((q11EdgeS003G036082P06LogK : Rat) * L2.lo)) = N3.frac (3903077903214597011693505737387518171333204008240716335324449622467288070675266412580362192003970213314832111479165270691360213637157907151666984668569262354339614092807527) (6156652658606465017399796434413146470987701516379259853997394723910710138522985698593091010358871936644064424254161818958057363419013914304971479187456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1019815558707441741039004144830680277059657962654225305645662741866442161777503678627779153057606989736741902934923275786609648026507535 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1173766948754715029470001626547490813447709110043436141939122212730799417129432409434172545323284454516088454132133087904684355982628351673863595229175611392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21519060727169775540283363153370664913208000350796329268883907233397989314039594172959829997593548332794954992422439944919213193014853114020832579201552875520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-60358950175685689965082966855984154648353997471084480263284024110981156371853114885789281182824071725086720643691757314898428864480408 : Int) * 1173766948754715029470001626547490813447709110043436141939122212730799417129432409434172545323284454516088454132133087904684355982628351673863595229175611392 + (31247480386174280723294574865468570462259212312069368262084436935608027948226950581674923920455649380553781503530910829098283237327828959 : Int) * 1019815558707441741039004144830680277059657962654225305645662741866442161777503678627779153057606989736741902934923275786609648026507535) * (21519060727169775540283363153370664913208000350796329268883907233397989314039594172959829997593548332794954992422439944919213193014853114020832579201552875520 : Int) = (-1273630219865478825961176699819952201486163822360193436538099105154357247155917471655251313234305279800637160329720024633495564843475373296824114444764768861 : Int) * 1019815558707441741039004144830680277059657962654225305645662741866442161777503678627779153057606989736741902934923275786609648026507535 * 1173766948754715029470001626547490813447709110043436141939122212730799417129432409434172545323284454516088454132133087904684355982628351673863595229175611392 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P06LogY) * q11EdgeS003G036082P06LogP6) / ((1 : Rat) - (q11EdgeS003G036082P06LogY ^ 2))))) = N3.frac (-1273630219865478825961176699819952201486163822360193436538099105154357247155917471655251313234305279800637160329720024633495564843475373296824114444764768861) (21519060727169775540283363153370664913208000350796329268883907233397989314039594172959829997593548332794954992422439944919213193014853114020832579201552875520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21519060727169775540283363153370664913208000350796329268883907233397989314039594172959829997593548332794954992422439944919213193014853114020832579201552875520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1036324131138 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (64557182181509326620850089460111994739624001052388987806651721700193967942118782518879489992780644998384864977267319834757639579044559342062497737604658626560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1273630219865478825961176699819952201486163822360193436538099105154357247155917471655251313234305279800637160329720024633495564843475373296824114444764768861 : Int) * 1036324131138 + (1 : Int) * 21519060727169775540283363153370664913208000350796329268883907233397989314039594172959829997593548332794954992422439944919213193014853114020832579201552875520) * (64557182181509326620850089460111994739624001052388987806651721700193967942118782518879489992780644998384864977267319834757639579044559342062497737604658626560 : Int) = (-3820890659534142085384323979501274220636891904450842354193200255282254310135314241316546195301479315035788808278897828599888623266103600950142803011839901463 : Int) * 21519060727169775540283363153370664913208000350796329268883907233397989314039594172959829997593548332794954992422439944919213193014853114020832579201552875520 * 1036324131138 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P06LogY) * q11EdgeS003G036082P06LogP6) / ((1 : Rat) - (q11EdgeS003G036082P06LogY ^ 2))))) + ((q11EdgeS003G036082P06LogUp - q11EdgeS003G036082P06LogDown) / q11EdgeS003G036082P06LogDown)) = N3.frac (-3820890659534142085384323979501274220636891904450842354193200255282254310135314241316546195301479315035788808278897828599888623266103600950142803011839901463) (64557182181509326620850089460111994739624001052388987806651721700193967942118782518879489992780644998384864977267319834757639579044559342062497737604658626560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G036082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (64557182181509326620850089460111994739624001052388987806651721700193967942118782518879489992780644998384864977267319834757639579044559342062497737604658626560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6156652658606465017399796434413146470987701516379259853997394723910710138522985698593091010358871936644064424254161818958057363419013914304971479187456000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3820890659534142085384323979501274220636891904450842354193200255282254310135314241316546195301479315035788808278897828599888623266103600950142803011839901463 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 64557182181509326620850089460111994739624001052388987806651721700193967942118782518879489992780644998384864977267319834757639579044559342062497737604658626560) * (6156652658606465017399796434413146470987701516379259853997394723910710138522985698593091010358871936644064424254161818958057363419013914304971479187456000000000000000000000 : Int) = (3903077903220537868245723806904583466553088202356487886552899865040152310174203824676985115535361344798791671296781191917852036989017002722793763844094941938085808716526233 : Int) * 64557182181509326620850089460111994739624001052388987806651721700193967942118782518879489992780644998384864977267319834757639579044559342062497737604658626560 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P06LogY) * q11EdgeS003G036082P06LogP6) / ((1 : Rat) - (q11EdgeS003G036082P06LogY ^ 2))))) + ((q11EdgeS003G036082P06LogUp - q11EdgeS003G036082P06LogDown) / q11EdgeS003G036082P06LogDown)) + ((q11EdgeS003G036082P06LogK : Rat) * L2.hi)) = N3.frac (3903077903220537868245723806904583466553088202356487886552899865040152310174203824676985115535361344798791671296781191917852036989017002722793763844094941938085808716526233) (6156652658606465017399796434413146470987701516379259853997394723910710138522985698593091010358871936644064424254161818958057363419013914304971479187456000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (6156652658606465017399796434413146470987701516379259853997394723910710138522985698593091010358871936644064424254161818958057363419013914304971479187456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (697047531616 : Int) * 6156652658606465017399796434413146470987701516379259853997394723910710138522985698593091010358871936644064424254161818958057363419013914304971479187456000000000000000000000 ≤ (3903077903214597011693505737387518171333204008240716335324449622467288070675266412580362192003970213314832111479165270691360213637157907151666984668569262354339614092807527 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1298164653009204494383501125511299692694460966930510693534251457356091515910585379641570932410357952568404167838575189997900643640316219919703365610651188702473545635069952 rfl
  have hInt115 : (3903077903214597011693505737387518171333204008240716335324449622467288070675266412580362192003970213314832111479165270691360213637157907151666984668569262354339614092807527 : Int) * 1099511627776 < ((697047531616 : Int)+1) * 6156652658606465017399796434413146470987701516379259853997394723910710138522985698593091010358871936644064424254161818958057363419013914304971479187456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4858488005597260523016295308901846778293240549448749160463143266554618622612400318951520077948513984075660256415586628960156719778697694385268113576804811297526454364930047 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P06LogY) * q11EdgeS003G036082P06LogP6) / ((1 : Rat) - (q11EdgeS003G036082P06LogY ^ 2))))) + ((q11EdgeS003G036082P06LogK : Rat) * L2.lo))) = N3.frac (697047531616) 1099511627776 := root129_rdn_cert (697047531616 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6156652658606465017399796434413146470987701516379259853997394723910710138522985698593091010358871936644064424254161818958057363419013914304971479187456000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((697047531618 : Int)-1) * 6156652658606465017399796434413146470987701516379259853997394723910710138522985698593091010358871936644064424254161818958057363419013914304971479187456000000000000000000000 < (3903077903220537868245723806904583466553088202356487886552899865040152310174203824676985115535361344798791671296781191917852036989017002722793763844094941938085808716526233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1673552852515744235012493648791015336152698735897149492648870991582369974090383325524317133710304064747662970898228438596685847422059663361071066036583751473127798035447807 rfl
  have hInt119 : (3903077903220537868245723806904583466553088202356487886552899865040152310174203824676985115535361344798791671296781191917852036989017002722793763844094941938085808716526233 : Int) * 1099511627776 ≤ (697047531618 : Int) * 6156652658606465017399796434413146470987701516379259853997394723910710138522985698593091010358871936644064424254161818958057363419013914304971479187456000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4483099806090720782387302785622131134835002780482110361348523732328340164432602373068773876648567871896401453355933380361371515996954250943900413150872248526872201964552192 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P06LogY) * q11EdgeS003G036082P06LogP6) / ((1 : Rat) - (q11EdgeS003G036082P06LogY ^ 2))))) + ((q11EdgeS003G036082P06LogUp - q11EdgeS003G036082P06LogDown) / q11EdgeS003G036082P06LogDown)) + ((q11EdgeS003G036082P06LogK : Rat) * L2.hi))) = N3.frac (697047531618) 1099511627776 := root129_rup_cert (697047531618 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G036082P06LogPositive.lo = N3.frac (21782735363) (34359738368) := rfl
  have hBridge122 : q11EdgeS003G036082P06LogPositive.hi = N3.frac (348523765809) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (697047531616 : Int) * 34359738368 = (21782735363 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G036082P06LogY) * q11EdgeS003G036082P06LogP6) / ((1 : Rat) - (q11EdgeS003G036082P06LogY ^ 2))))) + ((q11EdgeS003G036082P06LogK : Rat) * L2.lo))) = q11EdgeS003G036082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (697047531618 : Int) * 549755813888 = (348523765809 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G036082P06LogY * q11EdgeS003G036082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G036082P06LogY) * q11EdgeS003G036082P06LogP6) / ((1 : Rat) - (q11EdgeS003G036082P06LogY ^ 2))))) + ((q11EdgeS003G036082P06LogUp - q11EdgeS003G036082P06LogDown) / q11EdgeS003G036082P06LogDown)) + ((q11EdgeS003G036082P06LogK : Rat) * L2.hi))) = q11EdgeS003G036082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G036082P06LogValue : QI := ⟨((21782735363 : Rat) / 34359738368), ((348523765809 : Rat) / 549755813888)⟩
theorem q11EdgeS003G036082P06LogValue_exact : logI q11EdgeS003G036082P06LogArgument = q11EdgeS003G036082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G036082P06LogArgument q11EdgeS003G036082P06LogK q11EdgeS003G036082P06LogPositive q11EdgeS003G036082P06LogValue q11EdgeS003G036082P06LogK_exact q11EdgeS003G036082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P06LogArgument = N3.frac (12730405010956752216136293484851702805201) (6753306188322459053755329023280025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6753306188322459053755329023280025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6753306188322459053755329023280024999999 rfl
  have hInt7 : (0 : Int) * 6753306188322459053755329023280025000000 < (12730405010956752216136293484851702805201 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12730405010956752216136293484851702805200 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G036082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P06LogPositive.lo = N3.frac (21782735363) (34359738368) := rfl
  have hBridge10 : q11EdgeS003G036082P06LogPositive.hi = N3.frac (348523765809) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G036082P06LogValue.lo = N3.frac (21782735363) (34359738368) := rfl
  have hBridge12 : q11EdgeS003G036082P06LogValue.hi = N3.frac (348523765809) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (21782735363 : Int) * 34359738368 = (21782735363 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS003G036082P06LogPositive.lo = q11EdgeS003G036082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (348523765809 : Int) * 549755813888 = (348523765809 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G036082P06LogPositive.hi = q11EdgeS003G036082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G036082P06AtanMagnitude : Rat := ((105212662018086008649 : Rat) / 40751696431250000000)
def q11EdgeS003G036082P06AtanReduced : Rat := ((40751696431250000000 : Rat) / 105212662018086008649)
def q11EdgeS003G036082P06AtanRatio : Rat := ((-23709269155586008649 : Rat) / 251177020467422017298)
def q11EdgeS003G036082P06AtanDown : Rat := ((-103785836277 : Rat) / 1099511627776)
def q11EdgeS003G036082P06AtanUp : Rat := ((-25946459069 : Rat) / 274877906944)
def q11EdgeS003G036082P06AtanIndex : Nat := 2
theorem q11EdgeS003G036082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G036082P06AtanArgument = q11EdgeS003G036082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G036082P06AtanArgument = N3.frac (105212662018086008649) (40751696431250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (0 : Int) * 40751696431250000000 ≤ (105212662018086008649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105212662018086008649 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G036082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G036082P06AtanMagnitude = N3.frac (105212662018086008649) (40751696431250000000) := rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (105212662018086008649 : Int) * 40751696431250000000 = (105212662018086008649 : Int) * 40751696431250000000 := rfl
  have hBridge11 : q11EdgeS003G036082P06AtanArgument = q11EdgeS003G036082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G036082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G036082P06AtanMagnitude = q11EdgeS003G036082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G036082P06AtanMagnitude = N3.frac (105212662018086008649) (40751696431250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt5 : (1 : Int) * 40751696431250000000 < (105212662018086008649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64460965586836008648 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G036082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (40751696431250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (105212662018086008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (105212662018086008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 40751696431250000000 * (105212662018086008649 : Int) = (40751696431250000000 : Int) * 1 * (105212662018086008649 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G036082P06AtanMagnitude) = N3.frac (40751696431250000000) (105212662018086008649) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G036082P06AtanReduced = N3.frac (40751696431250000000) (105212662018086008649) := rfl
  have hInt14 : (105212662018086008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (105212662018086008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (40751696431250000000 : Int) * 105212662018086008649 = (40751696431250000000 : Int) * 105212662018086008649 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G036082P06AtanMagnitude) = q11EdgeS003G036082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G036082P06AtanIndex_exact : atIdx q11EdgeS003G036082P06AtanReduced = q11EdgeS003G036082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G036082P06AtanReduced = N3.frac (40751696431250000000) (105212662018086008649) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (105212662018086008649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105212662018086008648 rfl
  have hInt12 : (1 : Int) * 105212662018086008649 ≤ (40751696431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 220800909431913991351 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (105212662018086008649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105212662018086008648 rfl
  have hInt24 : (3 : Int) * 105212662018086008649 ≤ (40751696431250000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10375585395741974053 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS003G036082P06AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (105212662018086008649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 105212662018086008648 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (40751696431250000000 : Int) * 8 < (5 : Int) * 105212662018086008649 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200049738640430043244 rfl
  have hBridge37 : q11EdgeS003G036082P06AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS003G036082P06AtanIndex]
theorem q11EdgeS003G036082P06AtanRatio_exact : (q11EdgeS003G036082P06AtanReduced - (q11EdgeS003G036082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G036082P06AtanReduced * ((q11EdgeS003G036082P06AtanIndex : Rat) / 4)) = q11EdgeS003G036082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G036082P06AtanReduced = N3.frac (40751696431250000000) (105212662018086008649) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS003G036082P06AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS003G036082P06AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS003G036082P06AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G036082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (105212662018086008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (210425324036172017298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((40751696431250000000 : Int) * 2 - (1 : Int) * 105212662018086008649) * (210425324036172017298 : Int) = (-23709269155586008649 : Int) * 105212662018086008649 * 2 := rfl
  have hBridge16 : (q11EdgeS003G036082P06AtanReduced - ((q11EdgeS003G036082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-23709269155586008649) (210425324036172017298) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (105212662018086008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (105212662018086008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40751696431250000000 : Int) * (1 : Int) * (105212662018086008649 : Int) = (20375848215625000000 : Int) * 105212662018086008649 * 2 := rfl
  have hBridge22 : (q11EdgeS003G036082P06AtanReduced * ((q11EdgeS003G036082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (20375848215625000000) (105212662018086008649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (105212662018086008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (105212662018086008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 105212662018086008649 + (20375848215625000000 : Int) * 1) * (105212662018086008649 : Int) = (125588510233711008649 : Int) * 1 * 105212662018086008649 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G036082P06AtanReduced * ((q11EdgeS003G036082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (125588510233711008649) (105212662018086008649) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (210425324036172017298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (105212662018086008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (251177020467422017298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (125588510233711008649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-23709269155586008649 : Int) * 105212662018086008649 * (251177020467422017298 : Int) = (-23709269155586008649 : Int) * 210425324036172017298 * (125588510233711008649 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G036082P06AtanReduced - ((q11EdgeS003G036082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P06AtanReduced * ((q11EdgeS003G036082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-23709269155586008649) (251177020467422017298) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G036082P06AtanRatio = N3.frac (-23709269155586008649) (251177020467422017298) := rfl
  have hInt35 : (251177020467422017298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (251177020467422017298 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-23709269155586008649 : Int) * 251177020467422017298 = (-23709269155586008649 : Int) * 251177020467422017298 := rfl
  have hBridge38 : ((q11EdgeS003G036082P06AtanReduced - ((q11EdgeS003G036082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G036082P06AtanReduced * ((q11EdgeS003G036082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G036082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G036082P06AtanDown_exact : rdn q11EdgeS003G036082P06AtanRatio = q11EdgeS003G036082P06AtanDown := by
  have hBridge1 : q11EdgeS003G036082P06AtanRatio = N3.frac (-23709269155586008649) (251177020467422017298) := rfl
  have hInt2 : 0 < (251177020467422017298 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-103785836277 : Int) * 251177020467422017298 ≤ (-23709269155586008649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 138858126722485284922 rfl
  have hInt4 : (-23709269155586008649 : Int) * 1099511627776 < ((-103785836277 : Int)+1) * 251177020467422017298 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112318893744936732375 rfl
  have hBridge5 : (rdn q11EdgeS003G036082P06AtanRatio) = N3.frac (-103785836277) 1099511627776 := root129_rdn_cert (-103785836277 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103785836277 : Int) * 1099511627776 = (-103785836277 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G036082P06AtanRatio) = q11EdgeS003G036082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G036082P06AtanUp_exact : rup q11EdgeS003G036082P06AtanRatio = q11EdgeS003G036082P06AtanUp := by
  have hBridge1 : q11EdgeS003G036082P06AtanRatio = N3.frac (-23709269155586008649) (251177020467422017298) := rfl
  have hInt2 : 0 < (251177020467422017298 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-103785836276 : Int)-1) * 251177020467422017298 < (-23709269155586008649 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 138858126722485284921 rfl
  have hInt4 : (-23709269155586008649 : Int) * 1099511627776 ≤ (-103785836276 : Int) * 251177020467422017298 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 112318893744936732376 rfl
  have hBridge5 : (rup q11EdgeS003G036082P06AtanRatio) = N3.frac (-103785836276) 1099511627776 := root129_rup_cert (-103785836276 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G036082P06AtanUp = N3.frac (-25946459069) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-103785836276 : Int) * 274877906944 = (-25946459069 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G036082P06AtanRatio) = q11EdgeS003G036082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G036082P06AtanH0 : Rat := ((991229222595074736553405474147568493055571611006209330499912756923613204469003812535285620094998860979922566219728007391317 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G036082P06AtanH1 : Rat := ((817986497625101169941374889062135612861104309659898394233467651844472597885199852754493464812147401 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G036082P06AtanH2 : Rat := ((135187339454732388615980304539772729984960200293053512703423257738965933157 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G036082P06AtanH3 : Rat := ((15965920219724671215623105698003094934543506433111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G036082P06AtanH4 : Rat := ((13201240517455474678781375 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G036082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G036082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G036082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G036082P06AtanP1 : Rat := ((10771499811716249220729 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G036082P06AtanP2 : Rat := ((116025208193803192412935654510632899763291441 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G036082P06AtanP3 : Rat := ((1249765508213889703400864558689001185013136089769464714176365480489 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G036082P06AtanP4 : Rat := ((13461848936415375459109439799870000853413643008098084480247695084542472182048741903856481 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G036082P06AtanP5 : Rat := ((145004303283950806585570399175856678878099520193312075212497333281709888727612730484073436873957143356106194649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G036082P06AtanP6 : Rat := ((1561913825521122011699250450879220571964213483878880476938401383590399128231326860920196883351667302588978359080986713000115839679121 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G036082P06AtanH6_exact : hsum (-q11EdgeS003G036082P06AtanDown ^ 2) 6 0 = q11EdgeS003G036082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103785836277 : Int) * (-103785836277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10771499811716249220729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06AtanDown ^ 2) = (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) := pow_two q11EdgeS003G036082P06AtanDown
  have hBridge8 : (q11EdgeS003G036082P06AtanDown ^ 2) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P06AtanDown ^ 2)) = N3.frac (-10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G036082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G036082P06AtanH5_exact : hsum (-q11EdgeS003G036082P06AtanDown ^ 2) 5 1 = q11EdgeS003G036082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103785836277 : Int) * (-103785836277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10771499811716249220729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06AtanDown ^ 2) = (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) := pow_two q11EdgeS003G036082P06AtanDown
  have hBridge8 : (q11EdgeS003G036082P06AtanDown ^ 2) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P06AtanDown ^ 2)) = N3.frac (-10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-10771499811716249220729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH6)) = q11EdgeS003G036082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P06AtanDown ^ 2) 5 0 q11EdgeS003G036082P06AtanH6 q11EdgeS003G036082P06AtanH5 q11EdgeS003G036082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_eb045839cdb6f867 : q11EdgeS003G036082P06AtanH4 = N3.frac (13201240517455474678781375) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P06AtanH4_exact : hsum (-q11EdgeS003G036082P06AtanDown ^ 2) 4 2 = q11EdgeS003G036082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103785836277 : Int) * (-103785836277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10771499811716249220729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06AtanDown ^ 2) = (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) := pow_two q11EdgeS003G036082P06AtanDown
  have hBridge8 : (q11EdgeS003G036082P06AtanDown ^ 2) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P06AtanDown ^ 2)) = N3.frac (-10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P06AtanH4 = N3.frac (13201240517455474678781375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb045839cdb6f867
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10771499811716249220729 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10771499811716249220729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH5) = N3.frac (-10771499811716249220729) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10771499811716249220729 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13201240517455474678781375 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH5)) = N3.frac (13201240517455474678781375) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13201240517455474678781375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13201240517455474678781375 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH5)) = q11EdgeS003G036082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P06AtanDown ^ 2) 4 1 q11EdgeS003G036082P06AtanH5 q11EdgeS003G036082P06AtanH4 q11EdgeS003G036082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ca5e49908d90ebf0 : q11EdgeS003G036082P06AtanH3 = N3.frac (15965920219724671215623105698003094934543506433111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P06AtanH3_exact : hsum (-q11EdgeS003G036082P06AtanDown ^ 2) 3 3 = q11EdgeS003G036082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103785836277 : Int) * (-103785836277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10771499811716249220729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06AtanDown ^ 2) = (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) := pow_two q11EdgeS003G036082P06AtanDown
  have hBridge8 : (q11EdgeS003G036082P06AtanDown ^ 2) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P06AtanDown ^ 2)) = N3.frac (-10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P06AtanH3 = N3.frac (15965920219724671215623105698003094934543506433111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ca5e49908d90ebf0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P06AtanH4 = N3.frac (13201240517455474678781375) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb045839cdb6f867
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10771499811716249220729 : Int) * (13201240517455474678781375 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-15799684416465840659632494553716897381678791375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH4) = N3.frac (-15799684416465840659632494553716897381678791375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-15799684416465840659632494553716897381678791375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15965920219724671215623105698003094934543506433111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH4)) = N3.frac (15965920219724671215623105698003094934543506433111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15965920219724671215623105698003094934543506433111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15965920219724671215623105698003094934543506433111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH4)) = q11EdgeS003G036082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P06AtanDown ^ 2) 3 2 q11EdgeS003G036082P06AtanH4 q11EdgeS003G036082P06AtanH3 q11EdgeS003G036082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2f9d6ff1c70e7227 : q11EdgeS003G036082P06AtanH2 = N3.frac (135187339454732388615980304539772729984960200293053512703423257738965933157) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P06AtanH2_exact : hsum (-q11EdgeS003G036082P06AtanDown ^ 2) 2 4 = q11EdgeS003G036082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103785836277 : Int) * (-103785836277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10771499811716249220729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06AtanDown ^ 2) = (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) := pow_two q11EdgeS003G036082P06AtanDown
  have hBridge8 : (q11EdgeS003G036082P06AtanDown ^ 2) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P06AtanDown ^ 2)) = N3.frac (-10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P06AtanH2 = N3.frac (135187339454732388615980304539772729984960200293053512703423257738965933157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f9d6ff1c70e7227
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P06AtanH3 = N3.frac (15965920219724671215623105698003094934543506433111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ca5e49908d90ebf0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10771499811716249220729 : Int) * (15965920219724671215623105698003094934543506433111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-171976906640640952386720603486399146751211953273829414388083952113157919 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH3) = N3.frac (-171976906640640952386720603486399146751211953273829414388083952113157919) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-171976906640640952386720603486399146751211953273829414388083952113157919 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135187339454732388615980304539772729984960200293053512703423257738965933157 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH3)) = N3.frac (135187339454732388615980304539772729984960200293053512703423257738965933157) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135187339454732388615980304539772729984960200293053512703423257738965933157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135187339454732388615980304539772729984960200293053512703423257738965933157 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH3)) = q11EdgeS003G036082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P06AtanDown ^ 2) 2 3 q11EdgeS003G036082P06AtanH3 q11EdgeS003G036082P06AtanH2 q11EdgeS003G036082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_5d690207c4cb3a27 : q11EdgeS003G036082P06AtanH1 = N3.frac (817986497625101169941374889062135612861104309659898394233467651844472597885199852754493464812147401) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P06AtanH1_exact : hsum (-q11EdgeS003G036082P06AtanDown ^ 2) 1 5 = q11EdgeS003G036082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103785836277 : Int) * (-103785836277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10771499811716249220729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06AtanDown ^ 2) = (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) := pow_two q11EdgeS003G036082P06AtanDown
  have hBridge8 : (q11EdgeS003G036082P06AtanDown ^ 2) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P06AtanDown ^ 2)) = N3.frac (-10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P06AtanH1 = N3.frac (817986497625101169941374889062135612861104309659898394233467651844472597885199852754493464812147401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d690207c4cb3a27
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P06AtanH2 = N3.frac (135187339454732388615980304539772729984960200293053512703423257738965933157) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2f9d6ff1c70e7227
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10771499811716249220729 : Int) * (135187339454732388615980304539772729984960200293053512703423257738965933157 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1456170401483070593569489271047317086978977149137640732047789055693998846782253001448979552811453 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH2) = N3.frac (-1456170401483070593569489271047317086978977149137640732047789055693998846782253001448979552811453) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1456170401483070593569489271047317086978977149137640732047789055693998846782253001448979552811453 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817986497625101169941374889062135612861104309659898394233467651844472597885199852754493464812147401 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH2)) = N3.frac (817986497625101169941374889062135612861104309659898394233467651844472597885199852754493464812147401) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817986497625101169941374889062135612861104309659898394233467651844472597885199852754493464812147401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817986497625101169941374889062135612861104309659898394233467651844472597885199852754493464812147401 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH2)) = q11EdgeS003G036082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P06AtanDown ^ 2) 1 4 q11EdgeS003G036082P06AtanH2 q11EdgeS003G036082P06AtanH1 q11EdgeS003G036082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_75fce9700351370a : q11EdgeS003G036082P06AtanH0 = N3.frac (991229222595074736553405474147568493055571611006209330499912756923613204469003812535285620094998860979922566219728007391317) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P06AtanH0_exact : hsum (-q11EdgeS003G036082P06AtanDown ^ 2) 0 6 = q11EdgeS003G036082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-103785836277 : Int) * (-103785836277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10771499811716249220729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G036082P06AtanDown ^ 2) = (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) := pow_two q11EdgeS003G036082P06AtanDown
  have hBridge8 : (q11EdgeS003G036082P06AtanDown ^ 2) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G036082P06AtanDown ^ 2)) = N3.frac (-10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G036082P06AtanH0 = N3.frac (991229222595074736553405474147568493055571611006209330499912756923613204469003812535285620094998860979922566219728007391317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75fce9700351370a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G036082P06AtanH1 = N3.frac (817986497625101169941374889062135612861104309659898394233467651844472597885199852754493464812147401) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d690207c4cb3a27
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10771499811716249220729 : Int) * (817986497625101169941374889062135612861104309659898394233467651844472597885199852754493464812147401 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2936980468385070464123407073591078561365119233041721939891095344536130007480047397127840917854204122900154989779777558443 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH1) = N3.frac (-2936980468385070464123407073591078561365119233041721939891095344536130007480047397127840917854204122900154989779777558443) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2936980468385070464123407073591078561365119233041721939891095344536130007480047397127840917854204122900154989779777558443 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991229222595074736553405474147568493055571611006209330499912756923613204469003812535285620094998860979922566219728007391317 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH1)) = N3.frac (991229222595074736553405474147568493055571611006209330499912756923613204469003812535285620094998860979922566219728007391317) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991229222595074736553405474147568493055571611006209330499912756923613204469003812535285620094998860979922566219728007391317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991229222595074736553405474147568493055571611006209330499912756923613204469003812535285620094998860979922566219728007391317 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G036082P06AtanDown ^ 2)) * q11EdgeS003G036082P06AtanH1)) = q11EdgeS003G036082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G036082P06AtanDown ^ 2) 0 5 q11EdgeS003G036082P06AtanH1 q11EdgeS003G036082P06AtanH0 q11EdgeS003G036082P06AtanH1_exact hBridge33
theorem q11EdgeS003G036082P06AtanP0_exact : (q11EdgeS003G036082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G036082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G036082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G036082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_eb598cc5e026ecc1 : q11EdgeS003G036082P06AtanP1 = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P06AtanP1_exact : (q11EdgeS003G036082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G036082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G036082P06AtanP1 = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb598cc5e026ecc1
  have hBridge2 : q11EdgeS003G036082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103785836277 : Int) * (-103785836277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10771499811716249220729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P06AtanDown ^ 2) = (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) := pow_two q11EdgeS003G036082P06AtanDown
  have hBridge10 : (q11EdgeS003G036082P06AtanDown ^ 2) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10771499811716249220729 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10771499811716249220729 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P06AtanP0 * (q11EdgeS003G036082P06AtanDown ^ 2)) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10771499811716249220729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10771499811716249220729 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P06AtanP0 * (q11EdgeS003G036082P06AtanDown ^ 2)) = q11EdgeS003G036082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P06AtanDown ^ 2) 0 q11EdgeS003G036082P06AtanP0 q11EdgeS003G036082P06AtanP1 q11EdgeS003G036082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d2133ddd58bf3a0e : q11EdgeS003G036082P06AtanP2 = N3.frac (116025208193803192412935654510632899763291441) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P06AtanP2_exact : (q11EdgeS003G036082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G036082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G036082P06AtanP2 = N3.frac (116025208193803192412935654510632899763291441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d2133ddd58bf3a0e
  have hBridge2 : q11EdgeS003G036082P06AtanP1 = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_eb598cc5e026ecc1
  have hBridge3 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103785836277 : Int) * (-103785836277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10771499811716249220729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P06AtanDown ^ 2) = (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) := pow_two q11EdgeS003G036082P06AtanDown
  have hBridge10 : (q11EdgeS003G036082P06AtanDown ^ 2) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10771499811716249220729 : Int) * (10771499811716249220729 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (116025208193803192412935654510632899763291441 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P06AtanP1 * (q11EdgeS003G036082P06AtanDown ^ 2)) = N3.frac (116025208193803192412935654510632899763291441) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (116025208193803192412935654510632899763291441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (116025208193803192412935654510632899763291441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P06AtanP1 * (q11EdgeS003G036082P06AtanDown ^ 2)) = q11EdgeS003G036082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P06AtanDown ^ 2) 1 q11EdgeS003G036082P06AtanP1 q11EdgeS003G036082P06AtanP2 q11EdgeS003G036082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_03f6ab4dc28de4f1 : q11EdgeS003G036082P06AtanP3 = N3.frac (1249765508213889703400864558689001185013136089769464714176365480489) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P06AtanP3_exact : (q11EdgeS003G036082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G036082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G036082P06AtanP3 = N3.frac (1249765508213889703400864558689001185013136089769464714176365480489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03f6ab4dc28de4f1
  have hBridge2 : q11EdgeS003G036082P06AtanP2 = N3.frac (116025208193803192412935654510632899763291441) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d2133ddd58bf3a0e
  have hBridge3 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103785836277 : Int) * (-103785836277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10771499811716249220729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P06AtanDown ^ 2) = (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) := pow_two q11EdgeS003G036082P06AtanDown
  have hBridge10 : (q11EdgeS003G036082P06AtanDown ^ 2) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (116025208193803192412935654510632899763291441 : Int) * (10771499811716249220729 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1249765508213889703400864558689001185013136089769464714176365480489 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P06AtanP2 * (q11EdgeS003G036082P06AtanDown ^ 2)) = N3.frac (1249765508213889703400864558689001185013136089769464714176365480489) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1249765508213889703400864558689001185013136089769464714176365480489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1249765508213889703400864558689001185013136089769464714176365480489 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P06AtanP2 * (q11EdgeS003G036082P06AtanDown ^ 2)) = q11EdgeS003G036082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P06AtanDown ^ 2) 2 q11EdgeS003G036082P06AtanP2 q11EdgeS003G036082P06AtanP3 q11EdgeS003G036082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_2f1f061a0a777761 : q11EdgeS003G036082P06AtanP4 = N3.frac (13461848936415375459109439799870000853413643008098084480247695084542472182048741903856481) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P06AtanP4_exact : (q11EdgeS003G036082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G036082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G036082P06AtanP4 = N3.frac (13461848936415375459109439799870000853413643008098084480247695084542472182048741903856481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f1f061a0a777761
  have hBridge2 : q11EdgeS003G036082P06AtanP3 = N3.frac (1249765508213889703400864558689001185013136089769464714176365480489) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_03f6ab4dc28de4f1
  have hBridge3 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103785836277 : Int) * (-103785836277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10771499811716249220729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P06AtanDown ^ 2) = (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) := pow_two q11EdgeS003G036082P06AtanDown
  have hBridge10 : (q11EdgeS003G036082P06AtanDown ^ 2) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1249765508213889703400864558689001185013136089769464714176365480489 : Int) * (10771499811716249220729 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (13461848936415375459109439799870000853413643008098084480247695084542472182048741903856481 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P06AtanP3 * (q11EdgeS003G036082P06AtanDown ^ 2)) = N3.frac (13461848936415375459109439799870000853413643008098084480247695084542472182048741903856481) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13461848936415375459109439799870000853413643008098084480247695084542472182048741903856481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (13461848936415375459109439799870000853413643008098084480247695084542472182048741903856481 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P06AtanP3 * (q11EdgeS003G036082P06AtanDown ^ 2)) = q11EdgeS003G036082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P06AtanDown ^ 2) 3 q11EdgeS003G036082P06AtanP3 q11EdgeS003G036082P06AtanP4 q11EdgeS003G036082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5da9ba3df3a5f14d : q11EdgeS003G036082P06AtanP5 = N3.frac (145004303283950806585570399175856678878099520193312075212497333281709888727612730484073436873957143356106194649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P06AtanP5_exact : (q11EdgeS003G036082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G036082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G036082P06AtanP5 = N3.frac (145004303283950806585570399175856678878099520193312075212497333281709888727612730484073436873957143356106194649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5da9ba3df3a5f14d
  have hBridge2 : q11EdgeS003G036082P06AtanP4 = N3.frac (13461848936415375459109439799870000853413643008098084480247695084542472182048741903856481) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2f1f061a0a777761
  have hBridge3 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103785836277 : Int) * (-103785836277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10771499811716249220729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P06AtanDown ^ 2) = (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) := pow_two q11EdgeS003G036082P06AtanDown
  have hBridge10 : (q11EdgeS003G036082P06AtanDown ^ 2) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13461848936415375459109439799870000853413643008098084480247695084542472182048741903856481 : Int) * (10771499811716249220729 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (145004303283950806585570399175856678878099520193312075212497333281709888727612730484073436873957143356106194649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P06AtanP4 * (q11EdgeS003G036082P06AtanDown ^ 2)) = N3.frac (145004303283950806585570399175856678878099520193312075212497333281709888727612730484073436873957143356106194649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (145004303283950806585570399175856678878099520193312075212497333281709888727612730484073436873957143356106194649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (145004303283950806585570399175856678878099520193312075212497333281709888727612730484073436873957143356106194649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P06AtanP4 * (q11EdgeS003G036082P06AtanDown ^ 2)) = q11EdgeS003G036082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P06AtanDown ^ 2) 4 q11EdgeS003G036082P06AtanP4 q11EdgeS003G036082P06AtanP5 q11EdgeS003G036082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_41a3c604f0dd841f : q11EdgeS003G036082P06AtanP6 = N3.frac (1561913825521122011699250450879220571964213483878880476938401383590399128231326860920196883351667302588978359080986713000115839679121) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P06AtanP6_exact : (q11EdgeS003G036082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G036082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G036082P06AtanP6 = N3.frac (1561913825521122011699250450879220571964213483878880476938401383590399128231326860920196883351667302588978359080986713000115839679121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_41a3c604f0dd841f
  have hBridge2 : q11EdgeS003G036082P06AtanP5 = N3.frac (145004303283950806585570399175856678878099520193312075212497333281709888727612730484073436873957143356106194649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5da9ba3df3a5f14d
  have hBridge3 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-103785836277 : Int) * (-103785836277 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10771499811716249220729 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G036082P06AtanDown ^ 2) = (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanDown) := pow_two q11EdgeS003G036082P06AtanDown
  have hBridge10 : (q11EdgeS003G036082P06AtanDown ^ 2) = N3.frac (10771499811716249220729) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (145004303283950806585570399175856678878099520193312075212497333281709888727612730484073436873957143356106194649 : Int) * (10771499811716249220729 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1561913825521122011699250450879220571964213483878880476938401383590399128231326860920196883351667302588978359080986713000115839679121 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G036082P06AtanP5 * (q11EdgeS003G036082P06AtanDown ^ 2)) = N3.frac (1561913825521122011699250450879220571964213483878880476938401383590399128231326860920196883351667302588978359080986713000115839679121) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1561913825521122011699250450879220571964213483878880476938401383590399128231326860920196883351667302588978359080986713000115839679121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1561913825521122011699250450879220571964213483878880476938401383590399128231326860920196883351667302588978359080986713000115839679121 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G036082P06AtanP5 * (q11EdgeS003G036082P06AtanDown ^ 2)) = q11EdgeS003G036082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G036082P06AtanDown ^ 2) 5 q11EdgeS003G036082P06AtanP5 q11EdgeS003G036082P06AtanP6 q11EdgeS003G036082P06AtanP5_exact hBridge19
def q11EdgeS003G036082P06AtanSeries : QI := ⟨((-1616795871692788378179983186237740177022440256108667991555093509525555098618697289614419104866786827207655867630247025465455340097304324481399217788058775700037 : Rat) / (5005 * 2 ^ 520)), ((-1616795871677039206195569420326425382237214360451319156770210813379085280973609508014095368924093844516283521121137356752018487889264744707409771763213413531067 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G036082P06AtanShifted : QI := ⟨((605419044432202382359018384326160514332776217670296197373763506529043732353839314994367617306133477745809138037427634355127727429439180066084150631141657220025733957251900107 : Rat) / (477313995361328125 * 2 ^ 520)), ((121083808886740868088655348504785013587322609989271832959842946704999237945531684150739207164823680735963910661262553214128335102039583919352910749851505216246948368175357809 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS003G036082P06AtanPositive : QI := ⟨((393613368412381285910743954336668285455553674764770979437663327221058921036350574796118702784062704852628907694245293328321203019287795978582728627451049098052716514761220239 : Rat) / (95462799072265625 * 2 ^ 520)), ((1968066842063408387646169789877366075911313213316228931492190009821469832191253916388582507263801148270750337146157173510390057104226938501294612439877192547588545097723403573 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G036082P06AtanValue : QI := ⟨((660401059759 : Rat) / 549755813888), ((41275066235 : Rat) / 34359738368)⟩
private theorem root158SharedFracBridge_494c2194edc0ce6a : q11EdgeS003G036082P06AtanSeries.lo = N3.frac (-1616795871692788378179983186237740177022440256108667991555093509525555098618697289614419104866786827207655867630247025465455340097304324481399217788058775700037) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46c6261c28dac262 : q11EdgeS003G036082P06AtanSeries.hi = N3.frac (-1616795871677039206195569420326425382237214360451319156770210813379085280973609508014095368924093844516283521121137356752018487889264744707409771763213413531067) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P06AtanSeries_exact : atser q11EdgeS003G036082P06AtanRatio = q11EdgeS003G036082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G036082P06AtanRatio q11EdgeS003G036082P06AtanDown q11EdgeS003G036082P06AtanUp q11EdgeS003G036082P06AtanH0 q11EdgeS003G036082P06AtanP6 q11EdgeS003G036082P06AtanSeries
    q11EdgeS003G036082P06AtanDown_exact q11EdgeS003G036082P06AtanUp_exact q11EdgeS003G036082P06AtanH0_exact q11EdgeS003G036082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P06AtanDown = N3.frac (-103785836277) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G036082P06AtanUp = N3.frac (-25946459069) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G036082P06AtanH0 = N3.frac (991229222595074736553405474147568493055571611006209330499912756923613204469003812535285620094998860979922566219728007391317) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_75fce9700351370a
  have hBridge7 : q11EdgeS003G036082P06AtanP6 = N3.frac (1561913825521122011699250450879220571964213483878880476938401383590399128231326860920196883351667302588978359080986713000115839679121) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_41a3c604f0dd841f
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-103785836277 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103785836276 rfl
  have hBridge11 : q11EdgeS003G036082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-103785836277 : Int) * (991229222595074736553405474147568493055571611006209330499912756923613204469003812535285620094998860979922566219728007391317 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-102875553809230415674510647806675099757909166682539572805653727952857818234295354409075953652611972972163727241818381782586672033406809 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanH0) = N3.frac (-102875553809230415674510647806675099757909166682539572805653727952857818234295354409075953652611972972163727241818381782586672033406809) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G036082P06AtanDown) = N3.frac (103785836277) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-103785836277) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (103785836277 : Int) * (1561913825521122011699250450879220571964213483878880476938401383590399128231326860920196883351667302588978359080986713000115839679121 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (162104532574317913311559285858569216983248156940929268077580600211423438351700018169935903298141809681473926200275403179042410018971632321272517 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G036082P06AtanDown) * q11EdgeS003G036082P06AtanP6) = N3.frac (162104532574317913311559285858569216983248156940929268077580600211423438351700018169935903298141809681473926200275403179042410018971632321272517) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (162104532574317913311559285858569216983248156940929268077580600211423438351700018169935903298141809681473926200275403179042410018971632321272517 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (162104532574317913311559285858569216983248156940929268077580600211423438351700018169935903298141809681473926200275403179042410018971632321272517 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G036082P06AtanDown) * q11EdgeS003G036082P06AtanP6) / (13 : Rat)) = N3.frac (162104532574317913311559285858569216983248156940929268077580600211423438351700018169935903298141809681473926200275403179042410018971632321272517) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-102875553809230415674510647806675099757909166682539572805653727952857818234295354409075953652611972972163727241818381782586672033406809 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (162104532574317913311559285858569216983248156940929268077580600211423438351700018169935903298141809681473926200275403179042410018971632321272517 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1616795871692788378179983186237740177022440256108667991555093509525555098618697289614419104866786827207655867630247025465455340097304324481399217788058775700037 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanH0) - (((-q11EdgeS003G036082P06AtanDown) * q11EdgeS003G036082P06AtanP6) / (13 : Rat))) = N3.frac (-1616795871692788378179983186237740177022440256108667991555093509525555098618697289614419104866786827207655867630247025465455340097304324481399217788058775700037) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-102875553809230415674510647806675099757909166682539572805653727952857818234295354409075953652611972972163727241818381782586672033406809 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (162104532574317913311559285858569216983248156940929268077580600211423438351700018169935903298141809681473926200275403179042410018971632321272517 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1616795871692663557689900961444490276372329157811590890474248993989135361556534493566888295852795976562116298436792290542281128036856461825684609631171395861947 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanH0) + (((-q11EdgeS003G036082P06AtanDown) * q11EdgeS003G036082P06AtanP6) / (13 : Rat))) = N3.frac (-1616795871692663557689900961444490276372329157811590890474248993989135361556534493566888295852795976562116298436792290542281128036856461825684609631171395861947) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-25946459069 : Int) * 1099511627776 - (-103785836277 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G036082P06AtanUp - q11EdgeS003G036082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1616795871692663557689900961444490276372329157811590890474248993989135361556534493566888295852795976562116298436792290542281128036856461825684609631171395861947 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1616795871677039206195569420326425382237214360451319156770210813379085280973609508014095368924093844516283521121137356752018487889264744707409771763213413531067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanH0) + (((-q11EdgeS003G036082P06AtanDown) * q11EdgeS003G036082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P06AtanUp - q11EdgeS003G036082P06AtanDown)) = N3.frac (-1616795871677039206195569420326425382237214360451319156770210813379085280973609508014095368924093844516283521121137356752018487889264744707409771763213413531067) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G036082P06AtanSeries.lo = N3.frac (-1616795871692788378179983186237740177022440256108667991555093509525555098618697289614419104866786827207655867630247025465455340097304324481399217788058775700037) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_494c2194edc0ce6a
  have hBridge53 : q11EdgeS003G036082P06AtanSeries.hi = N3.frac (-1616795871677039206195569420326425382237214360451319156770210813379085280973609508014095368924093844516283521121137356752018487889264744707409771763213413531067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46c6261c28dac262
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1616795871692788378179983186237740177022440256108667991555093509525555098618697289614419104866786827207655867630247025465455340097304324481399217788058775700037 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1616795871692788378179983186237740177022440256108667991555093509525555098618697289614419104866786827207655867630247025465455340097304324481399217788058775700037 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanH0) - (((-q11EdgeS003G036082P06AtanDown) * q11EdgeS003G036082P06AtanP6) / (13 : Rat))) = q11EdgeS003G036082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1616795871677039206195569420326425382237214360451319156770210813379085280973609508014095368924093844516283521121137356752018487889264744707409771763213413531067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1616795871677039206195569420326425382237214360451319156770210813379085280973609508014095368924093844516283521121137356752018487889264744707409771763213413531067 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G036082P06AtanDown * q11EdgeS003G036082P06AtanH0) + (((-q11EdgeS003G036082P06AtanDown) * q11EdgeS003G036082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G036082P06AtanUp - q11EdgeS003G036082P06AtanDown)) = q11EdgeS003G036082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_580327dbe724b4de : q11EdgeS003G036082P06AtanShifted.lo = N3.frac (605419044432202382359018384326160514332776217670296197373763506529043732353839314994367617306133477745809138037427634355127727429439180066084150631141657220025733957251900107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6c992e719c91dd64 : q11EdgeS003G036082P06AtanShifted.hi = N3.frac (121083808886740868088655348504785013587322609989271832959842946704999237945531684150739207164823680735963910661262553214128335102039583919352910749851505216246948368175357809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P06AtanShifted_exact : atanS q11EdgeS003G036082P06AtanReduced = q11EdgeS003G036082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G036082P06AtanReduced q11EdgeS003G036082P06AtanRatio q11EdgeS003G036082P06AtanIndex q11EdgeS003G036082P06AtanSeries q11EdgeS003G036082P06AtanShifted
    q11EdgeS003G036082P06AtanIndex_exact q11EdgeS003G036082P06AtanRatio_exact q11EdgeS003G036082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G036082P06AtanSeries.lo = N3.frac (-1616795871692788378179983186237740177022440256108667991555093509525555098618697289614419104866786827207655867630247025465455340097304324481399217788058775700037) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_494c2194edc0ce6a
  have hBridge9 : q11EdgeS003G036082P06AtanSeries.hi = N3.frac (-1616795871677039206195569420326425382237214360451319156770210813379085280973609508014095368924093844516283521121137356752018487889264744707409771763213413531067) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46c6261c28dac262
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1616795871692788378179983186237740177022440256108667991555093509525555098618697289614419104866786827207655867630247025465455340097304324481399217788058775700037 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (605419044432202382359018384326160514332776217670296197373763506529043732353839314994367617306133477745809138037427634355127727429439180066084150631141657220025733957251900107 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS003G036082P06AtanSeries.lo) = N3.frac (605419044432202382359018384326160514332776217670296197373763506529043732353839314994367617306133477745809138037427634355127727429439180066084150631141657220025733957251900107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1616795871677039206195569420326425382237214360451319156770210813379085280973609508014095368924093844516283521121137356752018487889264744707409771763213413531067 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (121083808886740868088655348504785013587322609989271832959842946704999237945531684150739207164823680735963910661262553214128335102039583919352910749851505216246948368175357809 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS003G036082P06AtanSeries.hi) = N3.frac (121083808886740868088655348504785013587322609989271832959842946704999237945531684150739207164823680735963910661262553214128335102039583919352910749851505216246948368175357809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G036082P06AtanShifted.lo = N3.frac (605419044432202382359018384326160514332776217670296197373763506529043732353839314994367617306133477745809138037427634355127727429439180066084150631141657220025733957251900107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_580327dbe724b4de
  have hBridge21 : q11EdgeS003G036082P06AtanShifted.hi = N3.frac (121083808886740868088655348504785013587322609989271832959842946704999237945531684150739207164823680735963910661262553214128335102039583919352910749851505216246948368175357809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c992e719c91dd64
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (605419044432202382359018384326160514332776217670296197373763506529043732353839314994367617306133477745809138037427634355127727429439180066084150631141657220025733957251900107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (605419044432202382359018384326160514332776217670296197373763506529043732353839314994367617306133477745809138037427634355127727429439180066084150631141657220025733957251900107 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS003G036082P06AtanSeries.lo) = q11EdgeS003G036082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (121083808886740868088655348504785013587322609989271832959842946704999237945531684150739207164823680735963910661262553214128335102039583919352910749851505216246948368175357809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (121083808886740868088655348504785013587322609989271832959842946704999237945531684150739207164823680735963910661262553214128335102039583919352910749851505216246948368175357809 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS003G036082P06AtanSeries.hi) = q11EdgeS003G036082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G036082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_aaffc6bc8eaa6ccf : q11EdgeS003G036082P06AtanPositive.lo = N3.frac (393613368412381285910743954336668285455553674764770979437663327221058921036350574796118702784062704852628907694245293328321203019287795978582728627451049098052716514761220239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_efc4aac4292450dd : q11EdgeS003G036082P06AtanPositive.hi = N3.frac (1968066842063408387646169789877366075911313213316228931492190009821469832191253916388582507263801148270750337146157173510390057104226938501294612439877192547588545097723403573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G036082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G036082P06AtanPositive_exact : atanP q11EdgeS003G036082P06AtanMagnitude = q11EdgeS003G036082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G036082P06AtanMagnitude q11EdgeS003G036082P06AtanReduced q11EdgeS003G036082P06AtanShifted q11EdgeS003G036082P06AtanPositive
    q11EdgeS003G036082P06AtanReduced_exact q11EdgeS003G036082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P06AtanMagnitude = N3.frac (105212662018086008649) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (1 : Int) * 40751696431250000000 < (105212662018086008649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64460965586836008648 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G036082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G036082P06AtanShifted.lo = N3.frac (605419044432202382359018384326160514332776217670296197373763506529043732353839314994367617306133477745809138037427634355127727429439180066084150631141657220025733957251900107) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_580327dbe724b4de
  have hBridge24 : q11EdgeS003G036082P06AtanShifted.hi = N3.frac (121083808886740868088655348504785013587322609989271832959842946704999237945531684150739207164823680735963910661262553214128335102039583919352910749851505216246948368175357809) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6c992e719c91dd64
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (121083808886740868088655348504785013587322609989271832959842946704999237945531684150739207164823680735963910661262553214128335102039583919352910749851505216246948368175357809 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (393613368412381285910743954336668285455553674764770979437663327221058921036350574796118702784062704852628907694245293328321203019287795978582728627451049098052716514761220239 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P06AtanShifted.hi) = N3.frac (393613368412381285910743954336668285455553674764770979437663327221058921036350574796118702784062704852628907694245293328321203019287795978582728627451049098052716514761220239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (605419044432202382359018384326160514332776217670296197373763506529043732353839314994367617306133477745809138037427634355127727429439180066084150631141657220025733957251900107 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1968066842063408387646169789877366075911313213316228931492190009821469832191253916388582507263801148270750337146157173510390057104226938501294612439877192547588545097723403573 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P06AtanShifted.lo) = N3.frac (1968066842063408387646169789877366075911313213316228931492190009821469832191253916388582507263801148270750337146157173510390057104226938501294612439877192547588545097723403573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G036082P06AtanPositive.lo = N3.frac (393613368412381285910743954336668285455553674764770979437663327221058921036350574796118702784062704852628907694245293328321203019287795978582728627451049098052716514761220239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaffc6bc8eaa6ccf
  have hBridge46 : q11EdgeS003G036082P06AtanPositive.hi = N3.frac (1968066842063408387646169789877366075911313213316228931492190009821469832191253916388582507263801148270750337146157173510390057104226938501294612439877192547588545097723403573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efc4aac4292450dd
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (393613368412381285910743954336668285455553674764770979437663327221058921036350574796118702784062704852628907694245293328321203019287795978582728627451049098052716514761220239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (393613368412381285910743954336668285455553674764770979437663327221058921036350574796118702784062704852628907694245293328321203019287795978582728627451049098052716514761220239 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G036082P06AtanShifted.hi) = q11EdgeS003G036082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1968066842063408387646169789877366075911313213316228931492190009821469832191253916388582507263801148270750337146157173510390057104226938501294612439877192547588545097723403573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1968066842063408387646169789877366075911313213316228931492190009821469832191253916388582507263801148270750337146157173510390057104226938501294612439877192547588545097723403573 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G036082P06AtanShifted.lo) = q11EdgeS003G036082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G036082P06AtanValue_exact : atanI q11EdgeS003G036082P06AtanArgument = q11EdgeS003G036082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G036082P06AtanArgument q11EdgeS003G036082P06AtanMagnitude q11EdgeS003G036082P06AtanPositive q11EdgeS003G036082P06AtanValue
    q11EdgeS003G036082P06AtanMagnitude_exact q11EdgeS003G036082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P06AtanArgument = N3.frac (105212662018086008649) (40751696431250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40751696431250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40751696431249999999 rfl
  have hInt7 : (0 : Int) * 40751696431250000000 ≤ (105212662018086008649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105212662018086008649 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G036082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G036082P06AtanPositive.lo = N3.frac (393613368412381285910743954336668285455553674764770979437663327221058921036350574796118702784062704852628907694245293328321203019287795978582728627451049098052716514761220239) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aaffc6bc8eaa6ccf
  have hBridge10 : q11EdgeS003G036082P06AtanPositive.hi = N3.frac (1968066842063408387646169789877366075911313213316228931492190009821469832191253916388582507263801148270750337146157173510390057104226938501294612439877192547588545097723403573) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efc4aac4292450dd
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1320802119518 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (393613368412381285910743954336668285455553674764770979437663327221058921036350574796118702784062704852628907694245293328321203019287795978582728627451049098052716514761220239 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 245909766384815561473311496998070335079581984032845760371067843556204743377796087228660549187553790047189897518280883341037145270924218881699077656858090203786796942925758464 rfl
  have hInt13 : (393613368412381285910743954336668285455553674764770979437663327221058921036350574796118702784062704852628907694245293328321203019287795978582728627451049098052716514761220239 : Int) * 1099511627776 < ((1320802119518 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 81756633465588239715008791654372340057303884776065025056209622390218249642311835715154787054269216083613859562887879766985502109318908962939107954838447396213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS003G036082P06AtanPositive.lo) = N3.frac (1320802119518) 1099511627776 := root129_rdn_cert (1320802119518 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1320802119520 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1968066842063408387646169789877366075911313213316228931492190009821469832191253916388582507263801148270750337146157173510390057104226938501294612439877192547588545097723403573 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1242637219753114201857813257463478887058304572207551031175549958111720507365225599213932226241962225191536095488606670960774128006476729051849013967670491889444454360204443647 rfl
  have hInt17 : (1968066842063408387646169789877366075911313213316228931492190009821469832191253916388582507263801148270750337146157173510390057104226938501294612439877192547588545097723403573 : Int) * 1099511627776 ≤ (1320802119520 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 395694779498904804083788185798734488626124771837002895960837371620394457735314015505144454967152805462482689917237144579339108894738910171341914090812196110555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS003G036082P06AtanPositive.hi) = N3.frac (1320802119520) 1099511627776 := root129_rup_cert (1320802119520 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G036082P06AtanValue.lo = N3.frac (660401059759) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G036082P06AtanValue.hi = N3.frac (41275066235) (34359738368) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1320802119518 : Int) * 549755813888 = (660401059759 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G036082P06AtanPositive.lo) = q11EdgeS003G036082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1320802119520 : Int) * 34359738368 = (41275066235 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G036082P06AtanPositive.hi) = q11EdgeS003G036082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G036082P06 : EV := ⟨⟨((-153254832301 : Rat) / 549755813888), ((-306509664599 : Rat) / 1099511627776)⟩, ⟨((21782735363 : Rat) / 68719476736), ((348523765809 : Rat) / 1099511627776)⟩, ⟨((660401059759 : Rat) / 549755813888), ((41275066235 : Rat) / 34359738368)⟩⟩
theorem q11EdgeS003G036082P06AtU_exact : edge q11EdgeS003G036082P06U q11EdgeS003G036082Y = q11EdgeS003G036082P06 := by
  refine q11Edge082_exact q11EdgeS003G036082P06U q11EdgeS003G036082Y q11EdgeS003G036082P06LogArgument q11EdgeS003G036082P06AtanArgument q11EdgeS003G036082P06LogValue q11EdgeS003G036082P06AtanValue q11EdgeS003G036082P06
    q11EdgeS003G036082P06LogArgument_exact q11EdgeS003G036082P06AtanArgument_exact q11EdgeS003G036082P06LogValue_exact q11EdgeS003G036082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G036082P06U = N3.frac (105212662018086008649) (82178501983928005000) := rfl
  have hBridge5 : q11EdgeS003G036082Y = N3.frac (8150339286250000) (16435700396785601) := rfl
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
  have hInt17 : 0 < (82178501983928005000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82178501983928004999 rfl
  have hInt18 : (0 : Int) * 82178501983928005000 ≤ (105212662018086008649 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 105212662018086008649 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G036082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (16435700396785601 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16435700396785600 rfl
  have hInt22 : (0 : Int) * 16435700396785601 ≤ (8150339286250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8150339286250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G036082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G036082P06LogValue.lo = N3.frac (21782735363) (34359738368) := rfl
  have hBridge25 : q11EdgeS003G036082P06LogValue.hi = N3.frac (348523765809) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (21782735363 : Int) * (68719476736 : Int) = (21782735363 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P06LogValue.lo) = N3.frac (21782735363) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (348523765809 : Int) * (1099511627776 : Int) = (348523765809 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P06LogValue.hi) = N3.frac (348523765809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G036082P06AtanValue.lo = N3.frac (660401059759) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G036082P06AtanValue.hi = N3.frac (41275066235) (34359738368) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((21782735363 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-46936741373 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P06LogValue.lo) - (1 : Rat)) = N3.frac (-46936741373) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5647263655283870385496391680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (105212662018086008649 : Int) * (-46936741373 : Int) * (5647263655283870385496391680000 : Int) = (-4938339506307763236427954135077 : Int) * 82178501983928005000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS003G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P06LogValue.lo) - (1 : Rat))) = N3.frac (-4938339506307763236427954135077) (5647263655283870385496391680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (8150339286250000 : Int) * (660401059759 : Int) * (564726365528387038549639168 : Int) = (336405793877181978563359375 : Int) * 16435700396785601 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G036082Y * q11EdgeS003G036082P06AtanValue.lo) = N3.frac (336405793877181978563359375) (564726365528387038549639168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5647263655283870385496391680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (564726365528387038549639168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5647263655283870385496391680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4938339506307763236427954135077 : Int) * 564726365528387038549639168 + (336405793877181978563359375 : Int) * 5647263655283870385496391680000) * (5647263655283870385496391680000 : Int) = (-1574281567535943450794360385077 : Int) * 5647263655283870385496391680000 * 564726365528387038549639168 := rfl
  have hBridge57 : ((q11EdgeS003G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P06AtanValue.lo)) = N3.frac (-1574281567535943450794360385077) (5647263655283870385496391680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((348523765809 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-750987861967 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P06LogValue.hi) - (1 : Rat)) = N3.frac (-750987861967) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (82178501983928005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (105212662018086008649 : Int) * (-750987861967 : Int) * (90356218484541926167942266880000 : Int) = (-79013432100818999120829180152583 : Int) * 82178501983928005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P06LogValue.hi) - (1 : Rat))) = N3.frac (-79013432100818999120829180152583) (90356218484541926167942266880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (16435700396785601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (35295397845524189909352448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (8150339286250000 : Int) * (41275066235 : Int) * (35295397845524189909352448 : Int) = (21025362117355710923046875 : Int) * 16435700396785601 * 34359738368 := rfl
  have hBridge72 : (q11EdgeS003G036082Y * q11EdgeS003G036082P06AtanValue.hi) = N3.frac (21025362117355710923046875) (35295397845524189909352448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (35295397845524189909352448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (90356218484541926167942266880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-79013432100818999120829180152583 : Int) * 35295397845524189909352448 + (21025362117355710923046875 : Int) * 90356218484541926167942266880000) * (90356218484541926167942266880000 : Int) = (-25188505080388379157829180152583 : Int) * 90356218484541926167942266880000 * 35295397845524189909352448 := rfl
  have hBridge77 : ((q11EdgeS003G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P06AtanValue.hi)) = N3.frac (-25188505080388379157829180152583) (90356218484541926167942266880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5647263655283870385496391680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-306509664602 : Int) * 5647263655283870385496391680000 ≤ (-1574281567535943450794360385077 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 925595988145711881240862261248 rfl
  have hInt80 : (-1574281567535943450794360385077 : Int) * 1099511627776 < ((-306509664602 : Int)+1) * 5647263655283870385496391680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4721667667138158504255529418751 rfl
  have hBridge81 : (rdn ((q11EdgeS003G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P06AtanValue.lo))) = N3.frac (-306509664602) 1099511627776 := root129_rdn_cert (-306509664602 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (90356218484541926167942266880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-306509664599 : Int)-1) * 90356218484541926167942266880000 < (-25188505080388379157829180152583 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39393572274913609434402067054591 rfl
  have hInt84 : (-25188505080388379157829180152583 : Int) * 1099511627776 ≤ (-306509664599 : Int) * 90356218484541926167942266880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50962646209628316733540199825408 rfl
  have hBridge85 : (rup ((q11EdgeS003G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P06AtanValue.hi))) = N3.frac (-306509664599) 1099511627776 := root129_rup_cert (-306509664599 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G036082P06.g.lo = N3.frac (-153254832301) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-306509664602 : Int) * 549755813888 = (-153254832301 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P06AtanValue.lo))) = q11EdgeS003G036082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G036082P06.g.hi = N3.frac (-306509664599) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-306509664599 : Int) * 1099511627776 = (-306509664599 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G036082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G036082Y * q11EdgeS003G036082P06AtanValue.hi))) = q11EdgeS003G036082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G036082P06.l.lo = N3.frac (21782735363) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (21782735363 : Int) * 68719476736 = (21782735363 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P06LogValue.lo) = q11EdgeS003G036082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G036082P06.l.hi = N3.frac (348523765809) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (348523765809 : Int) * 1099511627776 = (348523765809 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G036082P06LogValue.hi) = q11EdgeS003G036082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G036082P06.a.lo = N3.frac (660401059759) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (660401059759 : Int) * 549755813888 = (660401059759 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G036082P06AtanValue.lo = q11EdgeS003G036082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G036082P06.a.hi = N3.frac (41275066235) (34359738368) := rfl
  have hInt112 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (41275066235 : Int) * 34359738368 = (41275066235 : Int) * 34359738368 := rfl
  have hBridge115 : q11EdgeS003G036082P06AtanValue.hi = q11EdgeS003G036082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G036082P06_exact : edge (q11EdgeS003G036082X - pinnedEdge 6) q11EdgeS003G036082Y = q11EdgeS003G036082P06 := by
  rw [q11EdgeS003G036082P06U_exact]
  exact q11EdgeS003G036082P06AtU_exact

end Li2Lean.P0.Q11Data
end
