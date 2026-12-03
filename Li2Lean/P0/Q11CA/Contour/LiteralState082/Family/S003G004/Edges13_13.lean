/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G004.Coordinates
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
def q11EdgeS003G004082F04U : Rat := ((8682881962481657610941 : Rat) / 1261467645059924045000)
def q11EdgeS003G004082F04LogArgument : Rat := ((75467611021212756413511864546661391722905481 : Rat) / 1591300619533030512853638941169162025000000)
def q11EdgeS003G004082F04AtanArgument : Rat := ((8682881962481657610941 : Rat) / 274174847175000000000)
theorem q11EdgeS003G004082F04U_exact : q11EdgeS003G004082X + frequencyEdge 4 = q11EdgeS003G004082F04U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 2 + (9 : Int) * 1261467645059924045000) * (1261467645059924045000 : Int) = (8682881962481657610941 : Int) * 1261467645059924045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G004082X + frequencyEdge 4) = N3.frac (8682881962481657610941) (1261467645059924045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082F04U = N3.frac (8682881962481657610941) (1261467645059924045000) := rfl
  have hInt9 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8682881962481657610941 : Int) * 1261467645059924045000 = (8682881962481657610941 : Int) * 1261467645059924045000 := rfl
  have hBridge12 : (q11EdgeS003G004082X + frequencyEdge 4) = q11EdgeS003G004082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082F04LogArgument_exact : q11EdgeS003G004082F04U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082F04LogArgument := by
  have hBridge1 : q11EdgeS003G004082F04U = N3.frac (8682881962481657610941) (1261467645059924045000) := rfl
  have hInt2 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8682881962481657610941 : Int) * (8682881962481657610941 : Int) * (1591300619533030512853638941169162025000000 : Int) = (75392439174389321808031239546661391722905481 : Int) * 1261467645059924045000 * 1261467645059924045000 := rfl
  have hBridge6 : (q11EdgeS003G004082F04U * q11EdgeS003G004082F04U) = N3.frac (75392439174389321808031239546661391722905481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04U ^ 2) = (q11EdgeS003G004082F04U * q11EdgeS003G004082F04U) := pow_two q11EdgeS003G004082F04U
  have hBridge8 : (q11EdgeS003G004082F04U ^ 2) = N3.frac (75392439174389321808031239546661391722905481) (1591300619533030512853638941169162025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt10 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (54834969435000000 : Int) * (54834969435000000 : Int) * (63652024781321220514145557646766481 : Int) = (3006873872937384219225000000000000 : Int) * 252293529011984809 * 252293529011984809 := rfl
  have hBridge14 : (q11EdgeS003G004082Y * q11EdgeS003G004082Y) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G004082Y ^ 2) = (q11EdgeS003G004082Y * q11EdgeS003G004082Y) := pow_two q11EdgeS003G004082Y
  have hBridge16 : (q11EdgeS003G004082Y ^ 2) = N3.frac (3006873872937384219225000000000000) (63652024781321220514145557646766481) := hBridge15.trans hBridge14
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63652024781321220514145557646766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((75392439174389321808031239546661391722905481 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 1591300619533030512853638941169162025000000) * (1591300619533030512853638941169162025000000 : Int) = (75467611021212756413511864546661391722905481 : Int) * 1591300619533030512853638941169162025000000 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082F04U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (75467611021212756413511864546661391722905481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082F04LogArgument = N3.frac (75467611021212756413511864546661391722905481) (1591300619533030512853638941169162025000000) := rfl
  have hInt23 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (75467611021212756413511864546661391722905481 : Int) * 1591300619533030512853638941169162025000000 = (75467611021212756413511864546661391722905481 : Int) * 1591300619533030512853638941169162025000000 := rfl
  have hBridge26 : ((q11EdgeS003G004082F04U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082F04AtanArgument_exact : q11EdgeS003G004082F04U / q11EdgeS003G004082Y = q11EdgeS003G004082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G004082F04U = N3.frac (8682881962481657610941) (1261467645059924045000) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8682881962481657610941 : Int) * 252293529011984809 * (274174847175000000000 : Int) = (8682881962481657610941 : Int) * 1261467645059924045000 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082F04U / q11EdgeS003G004082Y) = N3.frac (8682881962481657610941) (274174847175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082F04AtanArgument = N3.frac (8682881962481657610941) (274174847175000000000) := rfl
  have hInt10 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8682881962481657610941 : Int) * 274174847175000000000 = (8682881962481657610941 : Int) * 274174847175000000000 := rfl
  have hBridge13 : (q11EdgeS003G004082F04U / q11EdgeS003G004082Y) = q11EdgeS003G004082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082F04LogK : Int := 6
def q11EdgeS003G004082F04LogDown : Rat := ((407378615033 : Rat) / 549755813888)
def q11EdgeS003G004082F04LogUp : Rat := ((814757230067 : Rat) / 1099511627776)
def q11EdgeS003G004082F04LogY : Rat := ((-142377198855 : Rat) / 957134428921)
theorem q11EdgeS003G004082F04LogK_exact : logRed q11EdgeS003G004082F04LogArgument = q11EdgeS003G004082F04LogK := by
  have hBridge1 : q11EdgeS003G004082F04LogArgument = N3.frac (75467611021212756413511864546661391722905481) (1591300619533030512853638941169162025000000) := rfl
  have hInt2 : (1591300619533030512853638941169162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-492439652816435574327107772650049634107079 : Int) * 75467611021212756413511864546661391722905481 + (23354005970963189170694152162751589170482598 : Int) * 1591300619533030512853638941169162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082F04LogArgument.num = (75467611021212756413511864546661391722905481 : Int) ∧ q11EdgeS003G004082F04LogArgument.den = (1591300619533030512853638941169162025000000 : Nat) := N3.canonical hInt2 (-492439652816435574327107772650049634107079) (23354005970963189170694152162751589170482598) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 75467611021212756413511864546661391722905481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (75467611021212756413511864546661391722905481 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 75467611021212756413511864546661391722905481 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1591300619533030512853638941169162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1591300619533030512853638941169162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1591300619533030512853638941169162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50921619825056976411316446117413184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (75467611021212756413511864546661391722905481 : Int) * 1 * (50921619825056976411316446117413184800000000 : Int) = (75467611021212756413511864546661391722905481 : Int) * 1591300619533030512853638941169162025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082F04LogArgument / pow2z (5 : Int)) = N3.frac (75467611021212756413511864546661391722905481) (50921619825056976411316446117413184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50921619825056976411316446117413184800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50921619825056976411316446117413184799999999 rfl
  have hInt41 : (4 : Int) * 50921619825056976411316446117413184800000000 < (75467611021212756413511864546661391722905481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22716353763410363595269809170331435968716442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G004082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G004082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 75467611021212756413511864546661391722905481 : Int) - (Nat.log2 1591300619533030512853638941169162025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G004082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G004082F04LogDown_exact : rdn (q11EdgeS003G004082F04LogArgument / pow2z q11EdgeS003G004082F04LogK) = q11EdgeS003G004082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G004082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G004082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F04LogArgument = N3.frac (75467611021212756413511864546661391722905481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101843239650113952822632892234826369600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75467611021212756413511864546661391722905481 : Int) * 1 * (101843239650113952822632892234826369600000000 : Int) = (75467611021212756413511864546661391722905481 : Int) * 1591300619533030512853638941169162025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F04LogArgument / pow2z q11EdgeS003G004082F04LogK) = N3.frac (75467611021212756413511864546661391722905481) (101843239650113952822632892234826369600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101843239650113952822632892234826369600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (814757230066 : Int) * 101843239650113952822632892234826369600000000 ≤ (75467611021212756413511864546661391722905481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24968266809636477959077805794630164902240256 rfl
  have hInt18 : (75467611021212756413511864546661391722905481 : Int) * 1099511627776 < ((814757230066 : Int)+1) * 101843239650113952822632892234826369600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 76874972840477474863555086440196204697759743 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082F04LogArgument / pow2z q11EdgeS003G004082F04LogK)) = N3.frac (814757230066) 1099511627776 := root129_rdn_cert (814757230066 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082F04LogDown = N3.frac (407378615033) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814757230066 : Int) * 549755813888 = (407378615033 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082F04LogArgument / pow2z q11EdgeS003G004082F04LogK)) = q11EdgeS003G004082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082F04LogUp_exact : rup (q11EdgeS003G004082F04LogArgument / pow2z q11EdgeS003G004082F04LogK) = q11EdgeS003G004082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G004082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G004082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F04LogArgument = N3.frac (75467611021212756413511864546661391722905481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (101843239650113952822632892234826369600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (75467611021212756413511864546661391722905481 : Int) * 1 * (101843239650113952822632892234826369600000000 : Int) = (75467611021212756413511864546661391722905481 : Int) * 1591300619533030512853638941169162025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F04LogArgument / pow2z q11EdgeS003G004082F04LogK) = N3.frac (75467611021212756413511864546661391722905481) (101843239650113952822632892234826369600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (101843239650113952822632892234826369600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((814757230067 : Int)-1) * 101843239650113952822632892234826369600000000 < (75467611021212756413511864546661391722905481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24968266809636477959077805794630164902240255 rfl
  have hInt18 : (75467611021212756413511864546661391722905481 : Int) * 1099511627776 ≤ (814757230067 : Int) * 101843239650113952822632892234826369600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 76874972840477474863555086440196204697759744 rfl
  have hBridge19 : (rup (q11EdgeS003G004082F04LogArgument / pow2z q11EdgeS003G004082F04LogK)) = N3.frac (814757230067) 1099511627776 := root129_rup_cert (814757230067 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082F04LogUp = N3.frac (814757230067) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (814757230067 : Int) * 1099511627776 = (814757230067 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082F04LogArgument / pow2z q11EdgeS003G004082F04LogK)) = q11EdgeS003G004082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082F04LogY_exact : logCoordinate q11EdgeS003G004082F04LogDown = q11EdgeS003G004082F04LogY := by
  have hBridge1 : q11EdgeS003G004082F04LogDown = N3.frac (407378615033) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((407378615033 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-142377198855 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082F04LogDown - (1 : Rat)) = N3.frac (-142377198855) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((407378615033 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (957134428921 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082F04LogDown + (1 : Rat)) = N3.frac (957134428921) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-142377198855 : Int) * 549755813888 * (957134428921 : Int) = (-142377198855 : Int) * 549755813888 * (957134428921 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082F04LogDown - (1 : Rat)) / (q11EdgeS003G004082F04LogDown + (1 : Rat))) = N3.frac (-142377198855) (957134428921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082F04LogDown = ((q11EdgeS003G004082F04LogDown - (1 : Rat)) / (q11EdgeS003G004082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082F04LogDown = N3.frac (-142377198855) (957134428921) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hInt23 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-142377198855 : Int) * 957134428921 = (-142377198855 : Int) * 957134428921 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082F04LogDown = q11EdgeS003G004082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082F04LogH0 : Rat := ((50055816687573412634220438386346824277976652507655115507767011521803549227289776896003491010646288652374953299092624607452 : Rat) / 49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477)
def q11EdgeS003G004082F04LogH1 : Rat := ((54965950670054709202996838942106300445361075469586709530155355312512448720413436048920421031791277 : Rat) / 162702972536645882796071597394695584657398967939009340422781255716025631463912300262733005582487591)
def q11EdgeS003G004082F04LogH2 : Rat := ((60152998828233572038863517299875428612318167211299798697551597871573776992 : Rat) / 296004531839445689218483146839672502344916252086673876467734198020140365585)
def q11EdgeS003G004082F04LogH3 : Rat := ((9393517158133546052830136479647825496138609573591 : Rat) / 64622310093139745260505431632450227521688184008237)
def q11EdgeS003G004082F04LogH4 : Rat := ((10259610866069382733265876 : Rat) / 90694525187566951321199859)
def q11EdgeS003G004082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082F04LogP1 : Rat := ((20271266753796213311025 : Rat) / 916106315025928801224241)
def q11EdgeS003G004082F04LogP2 : Rat := ((410924255803563667849788217340303393386550625 : Rat) / 839250780430386302084486125096756201580366026081)
def q11EdgeS003G004082F04LogP3 : Rat := ((8329955204999230841295986388234703484163419045940219185835033140625 : Rat) / 768842939842716075892164017765383122973808446978373705110997916935429521)
def q11EdgeS003G004082F04LogP4 : Rat := ((168858744007712628758197918524889268723554862890709804338103044348372677656962635687890625 : Rat) / 704341872453012479636673581795218981200861333069304503994724050718725677332953680791051972218561)
def q11EdgeS003G004082F04LogP5 : Rat := ((3422980643491330566586192892267662034903245708609791722040575370011722543749422839031083770568656848029306640625 : Rat) / 645252037291392013773709442132020978536508127034429762864720491427081697998651885493551038584895867815293881977623337201)
def q11EdgeS003G004082F04LogP6 : Rat := ((69388153717293777909900062112174750058976246614077599166427057431850867406121361259412042548483988279180868989800136127192051025390625 : Rat) / 591119466145990330773127245544658289867267119918488234893086501290376997554870648863548368270584537240766443866186122018295121666784860758289441)
theorem q11EdgeS003G004082F04LogH6_exact : hsum (q11EdgeS003G004082F04LogY ^ 2) 6 0 = q11EdgeS003G004082F04LogH6 := by
  have hBridge1 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hInt2 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142377198855 : Int) * (-142377198855 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 957134428921 * 957134428921 := rfl
  have hBridge6 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04LogY ^ 2) = (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) := pow_two q11EdgeS003G004082F04LogY
  have hBridge8 : (q11EdgeS003G004082F04LogY ^ 2) = N3.frac (20271266753796213311025) (916106315025928801224241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082F04LogH5_exact : hsum (q11EdgeS003G004082F04LogY ^ 2) 5 1 = q11EdgeS003G004082F04LogH5 := by
  have hBridge1 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hInt2 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142377198855 : Int) * (-142377198855 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 957134428921 * 957134428921 := rfl
  have hBridge6 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04LogY ^ 2) = (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) := pow_two q11EdgeS003G004082F04LogY
  have hBridge8 : (q11EdgeS003G004082F04LogY ^ 2) = N3.frac (20271266753796213311025) (916106315025928801224241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20271266753796213311025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 916106315025928801224241 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH6)) = q11EdgeS003G004082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F04LogY ^ 2) 5 0 q11EdgeS003G004082F04LogH6 q11EdgeS003G004082F04LogH5 q11EdgeS003G004082F04LogH6_exact hBridge32
theorem q11EdgeS003G004082F04LogH4_exact : hsum (q11EdgeS003G004082F04LogY ^ 2) 4 2 = q11EdgeS003G004082F04LogH4 := by
  have hBridge1 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hInt2 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142377198855 : Int) * (-142377198855 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 957134428921 * 957134428921 := rfl
  have hBridge6 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04LogY ^ 2) = (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) := pow_two q11EdgeS003G004082F04LogY
  have hBridge8 : (q11EdgeS003G004082F04LogY ^ 2) = N3.frac (20271266753796213311025) (916106315025928801224241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F04LogH4 = N3.frac (10259610866069382733265876) (90694525187566951321199859) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10077169465285216813466651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20271266753796213311025 : Int) * (1 : Int) * (10077169465285216813466651 : Int) = (20271266753796213311025 : Int) * 916106315025928801224241 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH5) = N3.frac (20271266753796213311025) (10077169465285216813466651) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10077169465285216813466651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (90694525187566951321199859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10077169465285216813466651 + (20271266753796213311025 : Int) * 9) * (90694525187566951321199859 : Int) = (10259610866069382733265876 : Int) * 9 * 10077169465285216813466651 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH5)) = N3.frac (10259610866069382733265876) (90694525187566951321199859) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (90694525187566951321199859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90694525187566951321199859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10259610866069382733265876 : Int) * 90694525187566951321199859 = (10259610866069382733265876 : Int) * 90694525187566951321199859 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH5)) = q11EdgeS003G004082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F04LogY ^ 2) 4 1 q11EdgeS003G004082F04LogH5 q11EdgeS003G004082F04LogH4 q11EdgeS003G004082F04LogH5_exact hBridge32
theorem q11EdgeS003G004082F04LogH3_exact : hsum (q11EdgeS003G004082F04LogY ^ 2) 3 3 = q11EdgeS003G004082F04LogH3 := by
  have hBridge1 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hInt2 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142377198855 : Int) * (-142377198855 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 957134428921 * 957134428921 := rfl
  have hBridge6 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04LogY ^ 2) = (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) := pow_two q11EdgeS003G004082F04LogY
  have hBridge8 : (q11EdgeS003G004082F04LogY ^ 2) = N3.frac (20271266753796213311025) (916106315025928801224241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F04LogH3 = N3.frac (9393517158133546052830136479647825496138609573591) (64622310093139745260505431632450227521688184008237) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F04LogH4 = N3.frac (10259610866069382733265876) (90694525187566951321199859) := rfl
  have hInt19 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90694525187566951321199859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9231758584734249322929347376064318217384026286891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20271266753796213311025 : Int) * (10259610866069382733265876 : Int) * (9231758584734249322929347376064318217384026286891 : Int) = (23108367628470961414398443369072468393511898100 : Int) * 916106315025928801224241 * 90694525187566951321199859 := rfl
  have hBridge23 : ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH4) = N3.frac (23108367628470961414398443369072468393511898100) (9231758584734249322929347376064318217384026286891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9231758584734249322929347376064318217384026286891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (64622310093139745260505431632450227521688184008237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9231758584734249322929347376064318217384026286891 + (23108367628470961414398443369072468393511898100 : Int) * 7) * (64622310093139745260505431632450227521688184008237 : Int) = (9393517158133546052830136479647825496138609573591 : Int) * 7 * 9231758584734249322929347376064318217384026286891 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH4)) = N3.frac (9393517158133546052830136479647825496138609573591) (64622310093139745260505431632450227521688184008237) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (64622310093139745260505431632450227521688184008237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (64622310093139745260505431632450227521688184008237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9393517158133546052830136479647825496138609573591 : Int) * 64622310093139745260505431632450227521688184008237 = (9393517158133546052830136479647825496138609573591 : Int) * 64622310093139745260505431632450227521688184008237 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH4)) = q11EdgeS003G004082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F04LogY ^ 2) 3 2 q11EdgeS003G004082F04LogH4 q11EdgeS003G004082F04LogH3 q11EdgeS003G004082F04LogH4_exact hBridge32
theorem q11EdgeS003G004082F04LogH2_exact : hsum (q11EdgeS003G004082F04LogY ^ 2) 2 4 = q11EdgeS003G004082F04LogH2 := by
  have hBridge1 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hInt2 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142377198855 : Int) * (-142377198855 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 957134428921 * 957134428921 := rfl
  have hBridge6 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04LogY ^ 2) = (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) := pow_two q11EdgeS003G004082F04LogY
  have hBridge8 : (q11EdgeS003G004082F04LogY ^ 2) = N3.frac (20271266753796213311025) (916106315025928801224241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F04LogH2 = N3.frac (60152998828233572038863517299875428612318167211299798697551597871573776992) (296004531839445689218483146839672502344916252086673876467734198020140365585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F04LogH3 = N3.frac (9393517158133546052830136479647825496138609573591) (64622310093139745260505431632450227521688184008237) := rfl
  have hInt19 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64622310093139745260505431632450227521688184008237 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (59200906367889137843696629367934500468983250417334775293546839604028073117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20271266753796213311025 : Int) * (9393517158133546052830136479647825496138609573591 : Int) * (59200906367889137843696629367934500468983250417334775293546839604028073117 : Int) = (190418492068886839033377586388185628666983358793004680800951653509140775 : Int) * 916106315025928801224241 * 64622310093139745260505431632450227521688184008237 := rfl
  have hBridge23 : ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH3) = N3.frac (190418492068886839033377586388185628666983358793004680800951653509140775) (59200906367889137843696629367934500468983250417334775293546839604028073117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (59200906367889137843696629367934500468983250417334775293546839604028073117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (296004531839445689218483146839672502344916252086673876467734198020140365585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 59200906367889137843696629367934500468983250417334775293546839604028073117 + (190418492068886839033377586388185628666983358793004680800951653509140775 : Int) * 5) * (296004531839445689218483146839672502344916252086673876467734198020140365585 : Int) = (60152998828233572038863517299875428612318167211299798697551597871573776992 : Int) * 5 * 59200906367889137843696629367934500468983250417334775293546839604028073117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH3)) = N3.frac (60152998828233572038863517299875428612318167211299798697551597871573776992) (296004531839445689218483146839672502344916252086673876467734198020140365585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (296004531839445689218483146839672502344916252086673876467734198020140365585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296004531839445689218483146839672502344916252086673876467734198020140365585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (60152998828233572038863517299875428612318167211299798697551597871573776992 : Int) * 296004531839445689218483146839672502344916252086673876467734198020140365585 = (60152998828233572038863517299875428612318167211299798697551597871573776992 : Int) * 296004531839445689218483146839672502344916252086673876467734198020140365585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH3)) = q11EdgeS003G004082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F04LogY ^ 2) 2 3 q11EdgeS003G004082F04LogH3 q11EdgeS003G004082F04LogH2 q11EdgeS003G004082F04LogH3_exact hBridge32
theorem q11EdgeS003G004082F04LogH1_exact : hsum (q11EdgeS003G004082F04LogY ^ 2) 1 5 = q11EdgeS003G004082F04LogH1 := by
  have hBridge1 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hInt2 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142377198855 : Int) * (-142377198855 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 957134428921 * 957134428921 := rfl
  have hBridge6 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04LogY ^ 2) = (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) := pow_two q11EdgeS003G004082F04LogY
  have hBridge8 : (q11EdgeS003G004082F04LogY ^ 2) = N3.frac (20271266753796213311025) (916106315025928801224241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F04LogH1 = N3.frac (54965950670054709202996838942106300445361075469586709530155355312512448720413436048920421031791277) (162702972536645882796071597394695584657398967939009340422781255716025631463912300262733005582487591) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F04LogH2 = N3.frac (60152998828233572038863517299875428612318167211299798697551597871573776992) (296004531839445689218483146839672502344916252086673876467734198020140365585) := rfl
  have hInt19 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (296004531839445689218483146839672502344916252086673876467734198020140365585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54234324178881960932023865798231861552466322646336446807593751905341877154637433420911001860829197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20271266753796213311025 : Int) * (60152998828233572038863517299875428612318167211299798697551597871573776992 : Int) * (54234324178881960932023865798231861552466322646336446807593751905341877154637433420911001860829197 : Int) = (243875497057582756990991047958146297631584274416754240853867802390190521925334209336473056987360 : Int) * 916106315025928801224241 * 296004531839445689218483146839672502344916252086673876467734198020140365585 := rfl
  have hBridge23 : ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH2) = N3.frac (243875497057582756990991047958146297631584274416754240853867802390190521925334209336473056987360) (54234324178881960932023865798231861552466322646336446807593751905341877154637433420911001860829197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54234324178881960932023865798231861552466322646336446807593751905341877154637433420911001860829197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (162702972536645882796071597394695584657398967939009340422781255716025631463912300262733005582487591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54234324178881960932023865798231861552466322646336446807593751905341877154637433420911001860829197 + (243875497057582756990991047958146297631584274416754240853867802390190521925334209336473056987360 : Int) * 3) * (162702972536645882796071597394695584657398967939009340422781255716025631463912300262733005582487591 : Int) = (54965950670054709202996838942106300445361075469586709530155355312512448720413436048920421031791277 : Int) * 3 * 54234324178881960932023865798231861552466322646336446807593751905341877154637433420911001860829197 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH2)) = N3.frac (54965950670054709202996838942106300445361075469586709530155355312512448720413436048920421031791277) (162702972536645882796071597394695584657398967939009340422781255716025631463912300262733005582487591) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (162702972536645882796071597394695584657398967939009340422781255716025631463912300262733005582487591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (162702972536645882796071597394695584657398967939009340422781255716025631463912300262733005582487591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (54965950670054709202996838942106300445361075469586709530155355312512448720413436048920421031791277 : Int) * 162702972536645882796071597394695584657398967939009340422781255716025631463912300262733005582487591 = (54965950670054709202996838942106300445361075469586709530155355312512448720413436048920421031791277 : Int) * 162702972536645882796071597394695584657398967939009340422781255716025631463912300262733005582487591 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH2)) = q11EdgeS003G004082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F04LogY ^ 2) 1 4 q11EdgeS003G004082F04LogH2 q11EdgeS003G004082F04LogH1 q11EdgeS003G004082F04LogH2_exact hBridge32
theorem q11EdgeS003G004082F04LogH0_exact : hsum (q11EdgeS003G004082F04LogY ^ 2) 0 6 = q11EdgeS003G004082F04LogH0 := by
  have hBridge1 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hInt2 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-142377198855 : Int) * (-142377198855 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 957134428921 * 957134428921 := rfl
  have hBridge6 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04LogY ^ 2) = (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) := pow_two q11EdgeS003G004082F04LogY
  have hBridge8 : (q11EdgeS003G004082F04LogY ^ 2) = N3.frac (20271266753796213311025) (916106315025928801224241) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F04LogH0 = N3.frac (50055816687573412634220438386346824277976652507655115507767011521803549227289776896003491010646288652374953299092624607452) (49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F04LogH1 = N3.frac (54965950670054709202996838942106300445361075469586709530155355312512448720413436048920421031791277) (162702972536645882796071597394695584657398967939009340422781255716025631463912300262733005582487591) := rfl
  have hInt19 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (162702972536645882796071597394695584657398967939009340422781255716025631463912300262733005582487591 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20271266753796213311025 : Int) * (54965950670054709202996838942106300445361075469586709530155355312512448720413436048920421031791277 : Int) * (49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477 : Int) = (371409816136227573644811342181208930665526726004023767183533681918258481393581713000061039609306830597324386815627642975 : Int) * 916106315025928801224241 * 162702972536645882796071597394695584657398967939009340422781255716025631463912300262733005582487591 := rfl
  have hBridge23 : ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH1) = N3.frac (371409816136227573644811342181208930665526726004023767183533681918258481393581713000061039609306830597324386815627642975) (49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477 + (371409816136227573644811342181208930665526726004023767183533681918258481393581713000061039609306830597324386815627642975 : Int) * 1) * (49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477 : Int) = (50055816687573412634220438386346824277976652507655115507767011521803549227289776896003491010646288652374953299092624607452 : Int) * 1 * 49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH1)) = N3.frac (50055816687573412634220438386346824277976652507655115507767011521803549227289776896003491010646288652374953299092624607452) (49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50055816687573412634220438386346824277976652507655115507767011521803549227289776896003491010646288652374953299092624607452 : Int) * 49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477 = (50055816687573412634220438386346824277976652507655115507767011521803549227289776896003491010646288652374953299092624607452 : Int) * 49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082F04LogY ^ 2) * q11EdgeS003G004082F04LogH1)) = q11EdgeS003G004082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F04LogY ^ 2) 0 5 q11EdgeS003G004082F04LogH1 q11EdgeS003G004082F04LogH0 q11EdgeS003G004082F04LogH1_exact hBridge32
theorem q11EdgeS003G004082F04LogP0_exact : (q11EdgeS003G004082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082F04LogP0 := by
  have hBridge1 : q11EdgeS003G004082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082F04LogP1_exact : (q11EdgeS003G004082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082F04LogP1 := by
  have hBridge1 : q11EdgeS003G004082F04LogP1 = N3.frac (20271266753796213311025) (916106315025928801224241) := rfl
  have hBridge2 : q11EdgeS003G004082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hInt4 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142377198855 : Int) * (-142377198855 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 957134428921 * 957134428921 := rfl
  have hBridge8 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F04LogY ^ 2) = (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) := pow_two q11EdgeS003G004082F04LogY
  have hBridge10 : (q11EdgeS003G004082F04LogY ^ 2) = N3.frac (20271266753796213311025) (916106315025928801224241) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20271266753796213311025 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 1 * 916106315025928801224241 := rfl
  have hBridge15 : (q11EdgeS003G004082F04LogP0 * (q11EdgeS003G004082F04LogY ^ 2)) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20271266753796213311025 : Int) * 916106315025928801224241 = (20271266753796213311025 : Int) * 916106315025928801224241 := rfl
  have hBridge19 : (q11EdgeS003G004082F04LogP0 * (q11EdgeS003G004082F04LogY ^ 2)) = q11EdgeS003G004082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F04LogY ^ 2) 0 q11EdgeS003G004082F04LogP0 q11EdgeS003G004082F04LogP1 q11EdgeS003G004082F04LogP0_exact hBridge19
theorem q11EdgeS003G004082F04LogP2_exact : (q11EdgeS003G004082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082F04LogP2 := by
  have hBridge1 : q11EdgeS003G004082F04LogP2 = N3.frac (410924255803563667849788217340303393386550625) (839250780430386302084486125096756201580366026081) := rfl
  have hBridge2 : q11EdgeS003G004082F04LogP1 = N3.frac (20271266753796213311025) (916106315025928801224241) := rfl
  have hBridge3 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hInt4 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142377198855 : Int) * (-142377198855 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 957134428921 * 957134428921 := rfl
  have hBridge8 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F04LogY ^ 2) = (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) := pow_two q11EdgeS003G004082F04LogY
  have hBridge10 : (q11EdgeS003G004082F04LogY ^ 2) = N3.frac (20271266753796213311025) (916106315025928801224241) := hBridge9.trans hBridge8
  have hInt11 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (839250780430386302084486125096756201580366026081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20271266753796213311025 : Int) * (20271266753796213311025 : Int) * (839250780430386302084486125096756201580366026081 : Int) = (410924255803563667849788217340303393386550625 : Int) * 916106315025928801224241 * 916106315025928801224241 := rfl
  have hBridge15 : (q11EdgeS003G004082F04LogP1 * (q11EdgeS003G004082F04LogY ^ 2)) = N3.frac (410924255803563667849788217340303393386550625) (839250780430386302084486125096756201580366026081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (839250780430386302084486125096756201580366026081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (839250780430386302084486125096756201580366026081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (410924255803563667849788217340303393386550625 : Int) * 839250780430386302084486125096756201580366026081 = (410924255803563667849788217340303393386550625 : Int) * 839250780430386302084486125096756201580366026081 := rfl
  have hBridge19 : (q11EdgeS003G004082F04LogP1 * (q11EdgeS003G004082F04LogY ^ 2)) = q11EdgeS003G004082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F04LogY ^ 2) 1 q11EdgeS003G004082F04LogP1 q11EdgeS003G004082F04LogP2 q11EdgeS003G004082F04LogP1_exact hBridge19
theorem q11EdgeS003G004082F04LogP3_exact : (q11EdgeS003G004082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082F04LogP3 := by
  have hBridge1 : q11EdgeS003G004082F04LogP3 = N3.frac (8329955204999230841295986388234703484163419045940219185835033140625) (768842939842716075892164017765383122973808446978373705110997916935429521) := rfl
  have hBridge2 : q11EdgeS003G004082F04LogP2 = N3.frac (410924255803563667849788217340303393386550625) (839250780430386302084486125096756201580366026081) := rfl
  have hBridge3 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hInt4 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142377198855 : Int) * (-142377198855 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 957134428921 * 957134428921 := rfl
  have hBridge8 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F04LogY ^ 2) = (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) := pow_two q11EdgeS003G004082F04LogY
  have hBridge10 : (q11EdgeS003G004082F04LogY ^ 2) = N3.frac (20271266753796213311025) (916106315025928801224241) := hBridge9.trans hBridge8
  have hInt11 : (839250780430386302084486125096756201580366026081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (768842939842716075892164017765383122973808446978373705110997916935429521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (410924255803563667849788217340303393386550625 : Int) * (20271266753796213311025 : Int) * (768842939842716075892164017765383122973808446978373705110997916935429521 : Int) = (8329955204999230841295986388234703484163419045940219185835033140625 : Int) * 839250780430386302084486125096756201580366026081 * 916106315025928801224241 := rfl
  have hBridge15 : (q11EdgeS003G004082F04LogP2 * (q11EdgeS003G004082F04LogY ^ 2)) = N3.frac (8329955204999230841295986388234703484163419045940219185835033140625) (768842939842716075892164017765383122973808446978373705110997916935429521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (768842939842716075892164017765383122973808446978373705110997916935429521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (768842939842716075892164017765383122973808446978373705110997916935429521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8329955204999230841295986388234703484163419045940219185835033140625 : Int) * 768842939842716075892164017765383122973808446978373705110997916935429521 = (8329955204999230841295986388234703484163419045940219185835033140625 : Int) * 768842939842716075892164017765383122973808446978373705110997916935429521 := rfl
  have hBridge19 : (q11EdgeS003G004082F04LogP2 * (q11EdgeS003G004082F04LogY ^ 2)) = q11EdgeS003G004082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F04LogY ^ 2) 2 q11EdgeS003G004082F04LogP2 q11EdgeS003G004082F04LogP3 q11EdgeS003G004082F04LogP2_exact hBridge19
theorem q11EdgeS003G004082F04LogP4_exact : (q11EdgeS003G004082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082F04LogP4 := by
  have hBridge1 : q11EdgeS003G004082F04LogP4 = N3.frac (168858744007712628758197918524889268723554862890709804338103044348372677656962635687890625) (704341872453012479636673581795218981200861333069304503994724050718725677332953680791051972218561) := rfl
  have hBridge2 : q11EdgeS003G004082F04LogP3 = N3.frac (8329955204999230841295986388234703484163419045940219185835033140625) (768842939842716075892164017765383122973808446978373705110997916935429521) := rfl
  have hBridge3 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hInt4 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142377198855 : Int) * (-142377198855 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 957134428921 * 957134428921 := rfl
  have hBridge8 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F04LogY ^ 2) = (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) := pow_two q11EdgeS003G004082F04LogY
  have hBridge10 : (q11EdgeS003G004082F04LogY ^ 2) = N3.frac (20271266753796213311025) (916106315025928801224241) := hBridge9.trans hBridge8
  have hInt11 : (768842939842716075892164017765383122973808446978373705110997916935429521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (704341872453012479636673581795218981200861333069304503994724050718725677332953680791051972218561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8329955204999230841295986388234703484163419045940219185835033140625 : Int) * (20271266753796213311025 : Int) * (704341872453012479636673581795218981200861333069304503994724050718725677332953680791051972218561 : Int) = (168858744007712628758197918524889268723554862890709804338103044348372677656962635687890625 : Int) * 768842939842716075892164017765383122973808446978373705110997916935429521 * 916106315025928801224241 := rfl
  have hBridge15 : (q11EdgeS003G004082F04LogP3 * (q11EdgeS003G004082F04LogY ^ 2)) = N3.frac (168858744007712628758197918524889268723554862890709804338103044348372677656962635687890625) (704341872453012479636673581795218981200861333069304503994724050718725677332953680791051972218561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (704341872453012479636673581795218981200861333069304503994724050718725677332953680791051972218561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (704341872453012479636673581795218981200861333069304503994724050718725677332953680791051972218561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (168858744007712628758197918524889268723554862890709804338103044348372677656962635687890625 : Int) * 704341872453012479636673581795218981200861333069304503994724050718725677332953680791051972218561 = (168858744007712628758197918524889268723554862890709804338103044348372677656962635687890625 : Int) * 704341872453012479636673581795218981200861333069304503994724050718725677332953680791051972218561 := rfl
  have hBridge19 : (q11EdgeS003G004082F04LogP3 * (q11EdgeS003G004082F04LogY ^ 2)) = q11EdgeS003G004082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F04LogY ^ 2) 3 q11EdgeS003G004082F04LogP3 q11EdgeS003G004082F04LogP4 q11EdgeS003G004082F04LogP3_exact hBridge19
theorem q11EdgeS003G004082F04LogP5_exact : (q11EdgeS003G004082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082F04LogP5 := by
  have hBridge1 : q11EdgeS003G004082F04LogP5 = N3.frac (3422980643491330566586192892267662034903245708609791722040575370011722543749422839031083770568656848029306640625) (645252037291392013773709442132020978536508127034429762864720491427081697998651885493551038584895867815293881977623337201) := rfl
  have hBridge2 : q11EdgeS003G004082F04LogP4 = N3.frac (168858744007712628758197918524889268723554862890709804338103044348372677656962635687890625) (704341872453012479636673581795218981200861333069304503994724050718725677332953680791051972218561) := rfl
  have hBridge3 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hInt4 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142377198855 : Int) * (-142377198855 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 957134428921 * 957134428921 := rfl
  have hBridge8 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F04LogY ^ 2) = (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) := pow_two q11EdgeS003G004082F04LogY
  have hBridge10 : (q11EdgeS003G004082F04LogY ^ 2) = N3.frac (20271266753796213311025) (916106315025928801224241) := hBridge9.trans hBridge8
  have hInt11 : (704341872453012479636673581795218981200861333069304503994724050718725677332953680791051972218561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (645252037291392013773709442132020978536508127034429762864720491427081697998651885493551038584895867815293881977623337201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (168858744007712628758197918524889268723554862890709804338103044348372677656962635687890625 : Int) * (20271266753796213311025 : Int) * (645252037291392013773709442132020978536508127034429762864720491427081697998651885493551038584895867815293881977623337201 : Int) = (3422980643491330566586192892267662034903245708609791722040575370011722543749422839031083770568656848029306640625 : Int) * 704341872453012479636673581795218981200861333069304503994724050718725677332953680791051972218561 * 916106315025928801224241 := rfl
  have hBridge15 : (q11EdgeS003G004082F04LogP4 * (q11EdgeS003G004082F04LogY ^ 2)) = N3.frac (3422980643491330566586192892267662034903245708609791722040575370011722543749422839031083770568656848029306640625) (645252037291392013773709442132020978536508127034429762864720491427081697998651885493551038584895867815293881977623337201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (645252037291392013773709442132020978536508127034429762864720491427081697998651885493551038584895867815293881977623337201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (645252037291392013773709442132020978536508127034429762864720491427081697998651885493551038584895867815293881977623337201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3422980643491330566586192892267662034903245708609791722040575370011722543749422839031083770568656848029306640625 : Int) * 645252037291392013773709442132020978536508127034429762864720491427081697998651885493551038584895867815293881977623337201 = (3422980643491330566586192892267662034903245708609791722040575370011722543749422839031083770568656848029306640625 : Int) * 645252037291392013773709442132020978536508127034429762864720491427081697998651885493551038584895867815293881977623337201 := rfl
  have hBridge19 : (q11EdgeS003G004082F04LogP4 * (q11EdgeS003G004082F04LogY ^ 2)) = q11EdgeS003G004082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F04LogY ^ 2) 4 q11EdgeS003G004082F04LogP4 q11EdgeS003G004082F04LogP5 q11EdgeS003G004082F04LogP4_exact hBridge19
theorem q11EdgeS003G004082F04LogP6_exact : (q11EdgeS003G004082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082F04LogP6 := by
  have hBridge1 : q11EdgeS003G004082F04LogP6 = N3.frac (69388153717293777909900062112174750058976246614077599166427057431850867406121361259412042548483988279180868989800136127192051025390625) (591119466145990330773127245544658289867267119918488234893086501290376997554870648863548368270584537240766443866186122018295121666784860758289441) := rfl
  have hBridge2 : q11EdgeS003G004082F04LogP5 = N3.frac (3422980643491330566586192892267662034903245708609791722040575370011722543749422839031083770568656848029306640625) (645252037291392013773709442132020978536508127034429762864720491427081697998651885493551038584895867815293881977623337201) := rfl
  have hBridge3 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hInt4 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-142377198855 : Int) * (-142377198855 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 957134428921 * 957134428921 := rfl
  have hBridge8 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F04LogY ^ 2) = (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) := pow_two q11EdgeS003G004082F04LogY
  have hBridge10 : (q11EdgeS003G004082F04LogY ^ 2) = N3.frac (20271266753796213311025) (916106315025928801224241) := hBridge9.trans hBridge8
  have hInt11 : (645252037291392013773709442132020978536508127034429762864720491427081697998651885493551038584895867815293881977623337201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (591119466145990330773127245544658289867267119918488234893086501290376997554870648863548368270584537240766443866186122018295121666784860758289441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3422980643491330566586192892267662034903245708609791722040575370011722543749422839031083770568656848029306640625 : Int) * (20271266753796213311025 : Int) * (591119466145990330773127245544658289867267119918488234893086501290376997554870648863548368270584537240766443866186122018295121666784860758289441 : Int) = (69388153717293777909900062112174750058976246614077599166427057431850867406121361259412042548483988279180868989800136127192051025390625 : Int) * 645252037291392013773709442132020978536508127034429762864720491427081697998651885493551038584895867815293881977623337201 * 916106315025928801224241 := rfl
  have hBridge15 : (q11EdgeS003G004082F04LogP5 * (q11EdgeS003G004082F04LogY ^ 2)) = N3.frac (69388153717293777909900062112174750058976246614077599166427057431850867406121361259412042548483988279180868989800136127192051025390625) (591119466145990330773127245544658289867267119918488234893086501290376997554870648863548368270584537240766443866186122018295121666784860758289441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (591119466145990330773127245544658289867267119918488234893086501290376997554870648863548368270584537240766443866186122018295121666784860758289441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (591119466145990330773127245544658289867267119918488234893086501290376997554870648863548368270584537240766443866186122018295121666784860758289441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69388153717293777909900062112174750058976246614077599166427057431850867406121361259412042548483988279180868989800136127192051025390625 : Int) * 591119466145990330773127245544658289867267119918488234893086501290376997554870648863548368270584537240766443866186122018295121666784860758289441 = (69388153717293777909900062112174750058976246614077599166427057431850867406121361259412042548483988279180868989800136127192051025390625 : Int) * 591119466145990330773127245544658289867267119918488234893086501290376997554870648863548368270584537240766443866186122018295121666784860758289441 := rfl
  have hBridge19 : (q11EdgeS003G004082F04LogP5 * (q11EdgeS003G004082F04LogY ^ 2)) = q11EdgeS003G004082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F04LogY ^ 2) 5 q11EdgeS003G004082F04LogP5 q11EdgeS003G004082F04LogP6 q11EdgeS003G004082F04LogP5_exact hBridge19
def q11EdgeS003G004082F04LogPositive : QI := ⟨((4243182375883 : Rat) / 1099511627776), ((1060795593991 : Rat) / 274877906944)⟩
theorem q11EdgeS003G004082F04LogPositive_exact : logPos q11EdgeS003G004082F04LogArgument q11EdgeS003G004082F04LogK = q11EdgeS003G004082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082F04LogArgument q11EdgeS003G004082F04LogK q11EdgeS003G004082F04LogDown q11EdgeS003G004082F04LogUp q11EdgeS003G004082F04LogY q11EdgeS003G004082F04LogH0 q11EdgeS003G004082F04LogP6 q11EdgeS003G004082F04LogPositive
    q11EdgeS003G004082F04LogDown_exact q11EdgeS003G004082F04LogUp_exact q11EdgeS003G004082F04LogY_exact q11EdgeS003G004082F04LogH0_exact q11EdgeS003G004082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F04LogDown = N3.frac (407378615033) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G004082F04LogUp = N3.frac (814757230067) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G004082F04LogY = N3.frac (-142377198855) (957134428921) := rfl
  have hBridge7 : q11EdgeS003G004082F04LogH0 = N3.frac (50055816687573412634220438386346824277976652507655115507767011521803549227289776896003491010646288652374953299092624607452) (49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477) := rfl
  have hBridge8 : q11EdgeS003G004082F04LogP6 = N3.frac (69388153717293777909900062112174750058976246614077599166427057431850867406121361259412042548483988279180868989800136127192051025390625) (591119466145990330773127245544658289867267119918488234893086501290376997554870648863548368270584537240766443866186122018295121666784860758289441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (407378615033 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 407378615032 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (957134428921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 957134428920 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-142377198855 : Int) * 1 < (0 : Int) * 957134428921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142377198854 rfl
  have hBridge16 : q11EdgeS003G004082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G004082F04LogY) = N3.frac (142377198855) (957134428921) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-142377198855) (957134428921))
  have hInt18 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (47554656397171638389477845582448939490393187447930217433599546941606666434221400900830739030912697166158589050005701895359543918439317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-142377198855 : Int) * (50055816687573412634220438386346824277976652507655115507767011521803549227289776896003491010646288652374953299092624607452 : Int) * (47554656397171638389477845582448939490393187447930217433599546941606666434221400900830739030912697166158589050005701895359543918439317 : Int) = (-7126806966376067178033372734038177117223223651129646790407338096448900096578618157830873694396991561526918693886248904799059718867460 : Int) * 957134428921 * 49684406871437185060575627044165615347311125781651091740583477839885290745896195183003429971036981821777628912276996964477 := rfl
  have hBridge22 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogH0) = N3.frac (-7126806966376067178033372734038177117223223651129646790407338096448900096578618157830873694396991561526918693886248904799059718867460) (47554656397171638389477845582448939490393187447930217433599546941606666434221400900830739030912697166158589050005701895359543918439317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (47554656397171638389477845582448939490393187447930217433599546941606666434221400900830739030912697166158589050005701895359543918439317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (47554656397171638389477845582448939490393187447930217433599546941606666434221400900830739030912697166158589050005701895359543918439317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7126806966376067178033372734038177117223223651129646790407338096448900096578618157830873694396991561526918693886248904799059718867460 : Int) * (47554656397171638389477845582448939490393187447930217433599546941606666434221400900830739030912697166158589050005701895359543918439317 : Int) = (-14253613932752134356066745468076354234446447302259293580814676192897800193157236315661747388793983123053837387772497809598119437734920 : Int) * 1 * 47554656397171638389477845582448939490393187447930217433599546941606666434221400900830739030912697166158589050005701895359543918439317 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogH0)) = N3.frac (-14253613932752134356066745468076354234446447302259293580814676192897800193157236315661747388793983123053837387772497809598119437734920) (47554656397171638389477845582448939490393187447930217433599546941606666434221400900830739030912697166158589050005701895359543918439317) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (591119466145990330773127245544658289867267119918488234893086501290376997554870648863548368270584537240766443866186122018295121666784860758289441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (565780792653728848058525038577652253874195195714142660774051653903618917147475731862037085118327327454794047330202057240276525190578341356053867128359323161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (142377198855 : Int) * (69388153717293777909900062112174750058976246614077599166427057431850867406121361259412042548483988279180868989800136127192051025390625 : Int) * (565780792653728848058525038577652253874195195714142660774051653903618917147475731862037085118327327454794047330202057240276525190578341356053867128359323161 : Int) = (9879290959988443669932047416521955705656784041894046778919367395827136559385579096294601622307225778008423840672476948087292221617347669677734375 : Int) * 957134428921 * 591119466145990330773127245544658289867267119918488234893086501290376997554870648863548368270584537240766443866186122018295121666784860758289441 := rfl
  have hBridge32 : ((-q11EdgeS003G004082F04LogY) * q11EdgeS003G004082F04LogP6) = N3.frac (9879290959988443669932047416521955705656784041894046778919367395827136559385579096294601622307225778008423840672476948087292221617347669677734375) (565780792653728848058525038577652253874195195714142660774051653903618917147475731862037085118327327454794047330202057240276525190578341356053867128359323161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (957134428921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-142377198855 : Int) * (-142377198855 : Int) * (916106315025928801224241 : Int) = (20271266753796213311025 : Int) * 957134428921 * 957134428921 := rfl
  have hBridge37 : (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) = N3.frac (20271266753796213311025) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G004082F04LogY ^ 2) = (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogY) := pow_two q11EdgeS003G004082F04LogY
  have hBridge39 : (q11EdgeS003G004082F04LogY ^ 2) = N3.frac (20271266753796213311025) (916106315025928801224241) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 916106315025928801224241 - (20271266753796213311025 : Int) * 1) * (916106315025928801224241 : Int) = (895835048272132587913216 : Int) * 1 * 916106315025928801224241 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G004082F04LogY ^ 2)) = N3.frac (895835048272132587913216) (916106315025928801224241) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (565780792653728848058525038577652253874195195714142660774051653903618917147475731862037085118327327454794047330202057240276525190578341356053867128359323161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (916106315025928801224241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (553261401417206927968345701644757769960379591514784601406742465991421403861170408462856584310834803328731597701979320823918364712444112643115397360318939136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (895835048272132587913216 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (9879290959988443669932047416521955705656784041894046778919367395827136559385579096294601622307225778008423840672476948087292221617347669677734375 : Int) * 916106315025928801224241 * (553261401417206927968345701644757769960379591514784601406742465991421403861170408462856584310834803328731597701979320823918364712444112643115397360318939136 : Int) = (9879290959988443669932047416521955705656784041894046778919367395827136559385579096294601622307225778008423840672476948087292221617347669677734375 : Int) * 565780792653728848058525038577652253874195195714142660774051653903618917147475731862037085118327327454794047330202057240276525190578341356053867128359323161 * (895835048272132587913216 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G004082F04LogY) * q11EdgeS003G004082F04LogP6) / ((1 : Rat) - (q11EdgeS003G004082F04LogY ^ 2))) = N3.frac (9879290959988443669932047416521955705656784041894046778919367395827136559385579096294601622307225778008423840672476948087292221617347669677734375) (553261401417206927968345701644757769960379591514784601406742465991421403861170408462856584310834803328731597701979320823918364712444112643115397360318939136) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (553261401417206927968345701644757769960379591514784601406742465991421403861170408462856584310834803328731597701979320823918364712444112643115397360318939136 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (276630700708603463984172850822378884980189795757392300703371232995710701930585204231428292155417401664365798850989660411959182356222056321557698680159469568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (9879290959988443669932047416521955705656784041894046778919367395827136559385579096294601622307225778008423840672476948087292221617347669677734375 : Int) * (276630700708603463984172850822378884980189795757392300703371232995710701930585204231428292155417401664365798850989660411959182356222056321557698680159469568 : Int) = (9879290959988443669932047416521955705656784041894046778919367395827136559385579096294601622307225778008423840672476948087292221617347669677734375 : Int) * 1 * 553261401417206927968345701644757769960379591514784601406742465991421403861170408462856584310834803328731597701979320823918364712444112643115397360318939136 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G004082F04LogY) * q11EdgeS003G004082F04LogP6) / ((1 : Rat) - (q11EdgeS003G004082F04LogY ^ 2)))) = N3.frac (9879290959988443669932047416521955705656784041894046778919367395827136559385579096294601622307225778008423840672476948087292221617347669677734375) (276630700708603463984172850822378884980189795757392300703371232995710701930585204231428292155417401664365798850989660411959182356222056321557698680159469568) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G004082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G004082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G004082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G004082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((814757230067 : Int) * 549755813888 - (407378615033 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G004082F04LogUp - q11EdgeS003G004082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (814757230066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (407378615033 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (814757230066 : Int) = (1 : Int) * 1099511627776 * (407378615033 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G004082F04LogUp - q11EdgeS003G004082F04LogDown) / q11EdgeS003G004082F04LogDown) = N3.frac (1) (814757230066) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (47554656397171638389477845582448939490393187447930217433599546941606666434221400900830739030912697166158589050005701895359543918439317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (276630700708603463984172850822378884980189795757392300703371232995710701930585204231428292155417401664365798850989660411959182356222056321557698680159469568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14253613932752134356066745468076354234446447302259293580814676192897800193157236315661747388793983123053837387772497809598119437734920 : Int) * 276630700708603463984172850822378884980189795757392300703371232995710701930585204231428292155417401664365798850989660411959182356222056321557698680159469568 - (9879290959988443669932047416521955705656784041894046778919367395827136559385579096294601622307225778008423840672476948087292221617347669677734375 : Int) * 47554656397171638389477845582448939490393187447930217433599546941606666434221400900830739030912697166158589050005701895359543918439317) * (21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736 : Int) = (-6384443463510380353721716498033847141216355385921600820877064928421127560363322911939949861089579918041898416694266830059686398754128552110488490709471898235 : Int) * 47554656397171638389477845582448939490393187447930217433599546941606666434221400900830739030912697166158589050005701895359543918439317 * 276630700708603463984172850822378884980189795757392300703371232995710701930585204231428292155417401664365798850989660411959182356222056321557698680159469568 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082F04LogY) * q11EdgeS003G004082F04LogP6) / ((1 : Rat) - (q11EdgeS003G004082F04LogY ^ 2))))) = N3.frac (-6384443463510380353721716498033847141216355385921600820877064928421127560363322911939949861089579918041898416694266830059686398754128552110488490709471898235) (21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G004082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (10156900384217484820738463169728838989007289063129046990470688314757215523078470576200474975570268596723635917437650609836987038340138595943423651872768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6384443463510380353721716498033847141216355385921600820877064928421127560363322911939949861089579918041898416694266830059686398754128552110488490709471898235 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736) * (10156900384217484820738463169728838989007289063129046990470688314757215523078470576200474975570268596723635917437650609836987038340138595943423651872768000000000000000000000 : Int) = (39197021309442642481382617882853937965180803729543183467923580573283693553473910910994654405920582449410837558827555747533653788507329198908432756173633976300114920198553161 : Int) * 21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082F04LogY) * q11EdgeS003G004082F04LogP6) / ((1 : Rat) - (q11EdgeS003G004082F04LogY ^ 2))))) + ((q11EdgeS003G004082F04LogK : Rat) * L2.lo)) = N3.frac (39197021309442642481382617882853937965180803729543183467923580573283693553473910910994654405920582449410837558827555747533653788507329198908432756173633976300114920198553161) (10156900384217484820738463169728838989007289063129046990470688314757215523078470576200474975570268596723635917437650609836987038340138595943423651872768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (47554656397171638389477845582448939490393187447930217433599546941606666434221400900830739030912697166158589050005701895359543918439317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (276630700708603463984172850822378884980189795757392300703371232995710701930585204231428292155417401664365798850989660411959182356222056321557698680159469568 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14253613932752134356066745468076354234446447302259293580814676192897800193157236315661747388793983123053837387772497809598119437734920 : Int) * 276630700708603463984172850822378884980189795757392300703371232995710701930585204231428292155417401664365798850989660411959182356222056321557698680159469568 + (9879290959988443669932047416521955705656784041894046778919367395827136559385579096294601622307225778008423840672476948087292221617347669677734375 : Int) * 47554656397171638389477845582448939490393187447930217433599546941606666434221400900830739030912697166158589050005701895359543918439317) * (21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736 : Int) = (-6384443461988969545883496172864311839071974207250456078425381724467544981405943881794570680260211268206585646880969558596124948748685549981416949579100804485 : Int) * 47554656397171638389477845582448939490393187447930217433599546941606666434221400900830739030912697166158589050005701895359543918439317 * 276630700708603463984172850822378884980189795757392300703371232995710701930585204231428292155417401664365798850989660411959182356222056321557698680159469568 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F04LogY) * q11EdgeS003G004082F04LogP6) / ((1 : Rat) - (q11EdgeS003G004082F04LogY ^ 2))))) = N3.frac (-6384443461988969545883496172864311839071974207250456078425381724467544981405943881794570680260211268206585646880969558596124948748685549981416949579100804485) (21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (814757230066 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6384443461988969545883496172864311839071974207250456078425381724467544981405943881794570680260211268206585646880969558596124948748685549981416949579100804485 : Int) * 814757230066 + (1 : Int) * 21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736) * (21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736 : Int) = (-6384443461962826097051704893020274020538450205112712507702814302161307655879592847678658763192387528895317708658914772302457339372161459704146862171026969989 : Int) * 21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736 * 814757230066 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F04LogY) * q11EdgeS003G004082F04LogP6) / ((1 : Rat) - (q11EdgeS003G004082F04LogY ^ 2))))) + ((q11EdgeS003G004082F04LogUp - q11EdgeS003G004082F04LogDown) / q11EdgeS003G004082F04LogDown)) = N3.frac (-6384443461962826097051704893020274020538450205112712507702814302161307655879592847678658763192387528895317708658914772302457339372161459704146862171026969989) (21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G004082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (10156900384217484820738463169728838989007289063129046990470688314757215523078470576200474975570268596723635917437650609836987038340138595943423651872768000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6384443461962826097051704893020274020538450205112712507702814302161307655879592847678658763192387528895317708658914772302457339372161459704146862171026969989 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736) * (10156900384217484820738463169728838989007289063129046990470688314757215523078470576200474975570268596723635917437650609836987038340138595943423651872768000000000000000000000 : Int) = (39197021310180573855359237121107029739662859888509642436102853373681440186721614260062966784894125022148293202963581604184085449374602680046980067378076724496983653027758519 : Int) * 21300563954562466726781309513323174143474614273319207154159584940669724048655060725819978495967139928156166511526203851720857041429098336759942798372279156736 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F04LogY) * q11EdgeS003G004082F04LogP6) / ((1 : Rat) - (q11EdgeS003G004082F04LogY ^ 2))))) + ((q11EdgeS003G004082F04LogUp - q11EdgeS003G004082F04LogDown) / q11EdgeS003G004082F04LogDown)) + ((q11EdgeS003G004082F04LogK : Rat) * L2.hi)) = N3.frac (39197021310180573855359237121107029739662859888509642436102853373681440186721614260062966784894125022148293202963581604184085449374602680046980067378076724496983653027758519) (10156900384217484820738463169728838989007289063129046990470688314757215523078470576200474975570268596723635917437650609836987038340138595943423651872768000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (10156900384217484820738463169728838989007289063129046990470688314757215523078470576200474975570268596723635917437650609836987038340138595943423651872768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4243182375883 : Int) * 10156900384217484820738463169728838989007289063129046990470688314757215523078470576200474975570268596723635917437650609836987038340138595943423651872768000000000000000000000 ≤ (39197021309442642481382617882853937965180803729543183467923580573283693553473910910994654405920582449410837558827555747533653788507329198908432756173633976300114920198553161 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4936036560289460356834106308558192325126532446702655023558062884064087528300119334971173671465334786639233888361661668137868579380865110802401907304617803375527171180199936 rfl
  have hInt115 : (39197021309442642481382617882853937965180803729543183467923580573283693553473910910994654405920582449410837558827555747533653788507329198908432756173633976300114920198553161 : Int) * 1099511627776 < ((4243182375883 : Int)+1) * 10156900384217484820738463169728838989007289063129046990470688314757215523078470576200474975570268596723635917437650609836987038340138595943423651872768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5220863823928024463904356861170646663880756616426391966912625430693127994778351241229301304104933810084402029075988941699118458959273485141021744568150196624472828819800063 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082F04LogY) * q11EdgeS003G004082F04LogP6) / ((1 : Rat) - (q11EdgeS003G004082F04LogY ^ 2))))) + ((q11EdgeS003G004082F04LogK : Rat) * L2.lo))) = N3.frac (4243182375883) 1099511627776 := root129_rdn_cert (4243182375883 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (10156900384217484820738463169728838989007289063129046990470688314757215523078470576200474975570268596723635917437650609836987038340138595943423651872768000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4243182375964 : Int)-1) * 10156900384217484820738463169728838989007289063129046990470688314757215523078470576200474975570268596723635917437650609836987038340138595943423651872768000000000000000000000 < (39197021310180573855359237121107029739662859888509642436102853373681440186721614260062966784894125022148293202963581604184085449374602680046980067378076724496983653027758519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3748132010903499514771156355732939853200925285884519535191338668092836429689350065383965813638582617348739302690563334401970645771965357713398950421207142613560138341023743 rfl
  have hInt119 : (39197021310180573855359237121107029739662859888509642436102853373681440186721614260062966784894125022148293202963581604184085449374602680046980067378076724496983653027758519 : Int) * 1099511627776 ≤ (4243182375964 : Int) * 10156900384217484820738463169728838989007289063129046990470688314757215523078470576200474975570268596723635917437650609836987038340138595943423651872768000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6408768373313985305967306813995899135806363777244527455279349646664379093389120510816509161931685979374896614747087275435016392568173238230024701451560857386439861658976256 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F04LogY) * q11EdgeS003G004082F04LogP6) / ((1 : Rat) - (q11EdgeS003G004082F04LogY ^ 2))))) + ((q11EdgeS003G004082F04LogUp - q11EdgeS003G004082F04LogDown) / q11EdgeS003G004082F04LogDown)) + ((q11EdgeS003G004082F04LogK : Rat) * L2.hi))) = N3.frac (4243182375964) 1099511627776 := root129_rup_cert (4243182375964 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G004082F04LogPositive.lo = N3.frac (4243182375883) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G004082F04LogPositive.hi = N3.frac (1060795593991) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4243182375883 : Int) * 1099511627776 = (4243182375883 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082F04LogY) * q11EdgeS003G004082F04LogP6) / ((1 : Rat) - (q11EdgeS003G004082F04LogY ^ 2))))) + ((q11EdgeS003G004082F04LogK : Rat) * L2.lo))) = q11EdgeS003G004082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4243182375964 : Int) * 274877906944 = (1060795593991 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G004082F04LogY * q11EdgeS003G004082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082F04LogY) * q11EdgeS003G004082F04LogP6) / ((1 : Rat) - (q11EdgeS003G004082F04LogY ^ 2))))) + ((q11EdgeS003G004082F04LogUp - q11EdgeS003G004082F04LogDown) / q11EdgeS003G004082F04LogDown)) + ((q11EdgeS003G004082F04LogK : Rat) * L2.hi))) = q11EdgeS003G004082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G004082F04LogValue : QI := ⟨((4243182375883 : Rat) / 1099511627776), ((1060795593991 : Rat) / 274877906944)⟩
theorem q11EdgeS003G004082F04LogValue_exact : logI q11EdgeS003G004082F04LogArgument = q11EdgeS003G004082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082F04LogArgument q11EdgeS003G004082F04LogK q11EdgeS003G004082F04LogPositive q11EdgeS003G004082F04LogValue q11EdgeS003G004082F04LogK_exact q11EdgeS003G004082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F04LogArgument = N3.frac (75467611021212756413511864546661391722905481) (1591300619533030512853638941169162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt7 : (0 : Int) * 1591300619533030512853638941169162025000000 < (75467611021212756413511864546661391722905481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 75467611021212756413511864546661391722905480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082F04LogPositive.lo = N3.frac (4243182375883) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G004082F04LogPositive.hi = N3.frac (1060795593991) (274877906944) := rfl
  have hBridge11 : q11EdgeS003G004082F04LogValue.lo = N3.frac (4243182375883) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G004082F04LogValue.hi = N3.frac (1060795593991) (274877906944) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4243182375883 : Int) * 1099511627776 = (4243182375883 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G004082F04LogPositive.lo = q11EdgeS003G004082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1060795593991 : Int) * 274877906944 = (1060795593991 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS003G004082F04LogPositive.hi = q11EdgeS003G004082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082F04AtanMagnitude : Rat := ((8682881962481657610941 : Rat) / 274174847175000000000)
def q11EdgeS003G004082F04AtanReduced : Rat := ((274174847175000000000 : Rat) / 8682881962481657610941)
def q11EdgeS003G004082F04AtanRatio : Rat := ((274174847175000000000 : Rat) / 8682881962481657610941)
def q11EdgeS003G004082F04AtanDown : Rat := ((34718706739 : Rat) / 1099511627776)
def q11EdgeS003G004082F04AtanUp : Rat := ((8679676685 : Rat) / 274877906944)
def q11EdgeS003G004082F04AtanIndex : Nat := 0
theorem q11EdgeS003G004082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082F04AtanArgument = q11EdgeS003G004082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082F04AtanArgument = N3.frac (8682881962481657610941) (274174847175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (0 : Int) * 274174847175000000000 ≤ (8682881962481657610941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8682881962481657610941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082F04AtanMagnitude = N3.frac (8682881962481657610941) (274174847175000000000) := rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8682881962481657610941 : Int) * 274174847175000000000 = (8682881962481657610941 : Int) * 274174847175000000000 := rfl
  have hBridge11 : q11EdgeS003G004082F04AtanArgument = q11EdgeS003G004082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082F04AtanMagnitude = q11EdgeS003G004082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G004082F04AtanMagnitude = N3.frac (8682881962481657610941) (274174847175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (1 : Int) * 274174847175000000000 < (8682881962481657610941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8408707115306657610940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8682881962481657610941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8682881962481657610941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 274174847175000000000 * (8682881962481657610941 : Int) = (274174847175000000000 : Int) * 1 * (8682881962481657610941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082F04AtanMagnitude) = N3.frac (274174847175000000000) (8682881962481657610941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082F04AtanReduced = N3.frac (274174847175000000000) (8682881962481657610941) := rfl
  have hInt14 : (8682881962481657610941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8682881962481657610941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (274174847175000000000 : Int) * 8682881962481657610941 = (274174847175000000000 : Int) * 8682881962481657610941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082F04AtanMagnitude) = q11EdgeS003G004082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082F04AtanIndex_exact : atIdx q11EdgeS003G004082F04AtanReduced = q11EdgeS003G004082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G004082F04AtanReduced = N3.frac (274174847175000000000) (8682881962481657610941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8682881962481657610941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8682881962481657610940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (274174847175000000000 : Int) * 8 < (1 : Int) * 8682881962481657610941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6489483185081657610940 rfl
  have hBridge13 : q11EdgeS003G004082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G004082F04AtanIndex]
theorem q11EdgeS003G004082F04AtanRatio_exact : (q11EdgeS003G004082F04AtanReduced - (q11EdgeS003G004082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082F04AtanReduced * ((q11EdgeS003G004082F04AtanIndex : Rat) / 4)) = q11EdgeS003G004082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G004082F04AtanReduced = N3.frac (274174847175000000000) (8682881962481657610941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G004082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G004082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G004082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8682881962481657610941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8682881962481657610941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((274174847175000000000 : Int) * 1 - (0 : Int) * 8682881962481657610941) * (8682881962481657610941 : Int) = (274174847175000000000 : Int) * 8682881962481657610941 * 1 := rfl
  have hBridge16 : (q11EdgeS003G004082F04AtanReduced - ((q11EdgeS003G004082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (274174847175000000000) (8682881962481657610941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8682881962481657610941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (274174847175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8682881962481657610941 * 1 := rfl
  have hBridge22 : (q11EdgeS003G004082F04AtanReduced * ((q11EdgeS003G004082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082F04AtanReduced * ((q11EdgeS003G004082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8682881962481657610941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8682881962481657610941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274174847175000000000 : Int) * 1 * (8682881962481657610941 : Int) = (274174847175000000000 : Int) * 8682881962481657610941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082F04AtanReduced - ((q11EdgeS003G004082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082F04AtanReduced * ((q11EdgeS003G004082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (274174847175000000000) (8682881962481657610941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082F04AtanRatio = N3.frac (274174847175000000000) (8682881962481657610941) := rfl
  have hInt35 : (8682881962481657610941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8682881962481657610941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (274174847175000000000 : Int) * 8682881962481657610941 = (274174847175000000000 : Int) * 8682881962481657610941 := rfl
  have hBridge38 : ((q11EdgeS003G004082F04AtanReduced - ((q11EdgeS003G004082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082F04AtanReduced * ((q11EdgeS003G004082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082F04AtanDown_exact : rdn q11EdgeS003G004082F04AtanRatio = q11EdgeS003G004082F04AtanDown := by
  have hBridge1 : q11EdgeS003G004082F04AtanRatio = N3.frac (274174847175000000000) (8682881962481657610941) := rfl
  have hInt2 : 0 < (8682881962481657610941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (34718706739 : Int) * 8682881962481657610941 ≤ (274174847175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7866813871932063168601 rfl
  have hInt4 : (274174847175000000000 : Int) * 1099511627776 < ((34718706739 : Int)+1) * 8682881962481657610941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 816068090549594442339 rfl
  have hBridge5 : (rdn q11EdgeS003G004082F04AtanRatio) = N3.frac (34718706739) 1099511627776 := root129_rdn_cert (34718706739 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34718706739 : Int) * 1099511627776 = (34718706739 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082F04AtanRatio) = q11EdgeS003G004082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082F04AtanUp_exact : rup q11EdgeS003G004082F04AtanRatio = q11EdgeS003G004082F04AtanUp := by
  have hBridge1 : q11EdgeS003G004082F04AtanRatio = N3.frac (274174847175000000000) (8682881962481657610941) := rfl
  have hInt2 : 0 < (8682881962481657610941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((34718706740 : Int)-1) * 8682881962481657610941 < (274174847175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7866813871932063168600 rfl
  have hInt4 : (274174847175000000000 : Int) * 1099511627776 ≤ (34718706740 : Int) * 8682881962481657610941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 816068090549594442340 rfl
  have hBridge5 : (rup q11EdgeS003G004082F04AtanRatio) = N3.frac (34718706740) 1099511627776 := root129_rup_cert (34718706740 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082F04AtanUp = N3.frac (8679676685) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34718706740 : Int) * 274877906944 = (8679676685 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082F04AtanRatio) = q11EdgeS003G004082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082F04AtanH0 : Rat := ((8944523833295172951306218643237792740384668423824107693781431947035402978349457560918994097804374174660298936249321102608173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G004082F04AtanH1 : Rat := ((2465590168856753111467463139679413181161766986047969333627958831118009413983345644748068496222710427 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G004082F04AtanH2 : Rat := ((1223553661283561214507436805338345086211139928016326177326284252770004969693 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G004082F04AtanH3 : Rat := ((144576547276672316710176786620936056753554584951215 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G004082F04AtanH4 : Rat := ((13287335518382262765640847 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G004082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082F04AtanP1 : Rat := ((1205388597628684014121 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G004082F04AtanP2 : Rat := ((1452961671293245492870524346085293727402641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G004082F04AtanP3 : Rat := ((1751383431368394136100369353953826981225730981873511679096693561 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G004082F04AtanP4 : Rat := ((2111097618247261163754744200157418110474852617586852932826191690329808032228133774881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G004082F04AtanP5 : Rat := ((2544692997516321058111888968265199891440182698283467563395065308624557532328758846912653709177763639094601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G004082F04AtanP6 : Rat := ((3067343923671730533223205918502951286790457181530650761050249733172636104828583319973331776979468998280151632644547482738860721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G004082F04AtanH6_exact : hsum (-q11EdgeS003G004082F04AtanDown ^ 2) 6 0 = q11EdgeS003G004082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34718706739 : Int) * (34718706739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1205388597628684014121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04AtanDown ^ 2) = (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) := pow_two q11EdgeS003G004082F04AtanDown
  have hBridge8 : (q11EdgeS003G004082F04AtanDown ^ 2) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F04AtanDown ^ 2)) = N3.frac (-1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082F04AtanH5_exact : hsum (-q11EdgeS003G004082F04AtanDown ^ 2) 5 1 = q11EdgeS003G004082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34718706739 : Int) * (34718706739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1205388597628684014121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04AtanDown ^ 2) = (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) := pow_two q11EdgeS003G004082F04AtanDown
  have hBridge8 : (q11EdgeS003G004082F04AtanDown ^ 2) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F04AtanDown ^ 2)) = N3.frac (-1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1205388597628684014121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH6)) = q11EdgeS003G004082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F04AtanDown ^ 2) 5 0 q11EdgeS003G004082F04AtanH6 q11EdgeS003G004082F04AtanH5 q11EdgeS003G004082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5a6f2a5381cfc355 : q11EdgeS003G004082F04AtanH4 = N3.frac (13287335518382262765640847) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F04AtanH4_exact : hsum (-q11EdgeS003G004082F04AtanDown ^ 2) 4 2 = q11EdgeS003G004082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34718706739 : Int) * (34718706739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1205388597628684014121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04AtanDown ^ 2) = (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) := pow_two q11EdgeS003G004082F04AtanDown
  have hBridge8 : (q11EdgeS003G004082F04AtanDown ^ 2) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F04AtanDown ^ 2)) = N3.frac (-1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F04AtanH4 = N3.frac (13287335518382262765640847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a6f2a5381cfc355
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1205388597628684014121 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1205388597628684014121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH5) = N3.frac (-1205388597628684014121) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1205388597628684014121 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13287335518382262765640847 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH5)) = N3.frac (13287335518382262765640847) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13287335518382262765640847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13287335518382262765640847 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH5)) = q11EdgeS003G004082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F04AtanDown ^ 2) 4 1 q11EdgeS003G004082F04AtanH5 q11EdgeS003G004082F04AtanH4 q11EdgeS003G004082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_88126b8f21d7284e : q11EdgeS003G004082F04AtanH3 = N3.frac (144576547276672316710176786620936056753554584951215) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F04AtanH3_exact : hsum (-q11EdgeS003G004082F04AtanDown ^ 2) 3 3 = q11EdgeS003G004082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34718706739 : Int) * (34718706739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1205388597628684014121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04AtanDown ^ 2) = (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) := pow_two q11EdgeS003G004082F04AtanDown
  have hBridge8 : (q11EdgeS003G004082F04AtanDown ^ 2) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F04AtanDown ^ 2)) = N3.frac (-1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F04AtanH3 = N3.frac (144576547276672316710176786620936056753554584951215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_88126b8f21d7284e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F04AtanH4 = N3.frac (13287335518382262765640847) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5a6f2a5381cfc355
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1205388597628684014121 : Int) * (13287335518382262765640847 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-16016402726724598855430259710851741768962400487 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH4) = N3.frac (-16016402726724598855430259710851741768962400487) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-16016402726724598855430259710851741768962400487 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144576547276672316710176786620936056753554584951215 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH4)) = N3.frac (144576547276672316710176786620936056753554584951215) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144576547276672316710176786620936056753554584951215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144576547276672316710176786620936056753554584951215 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH4)) = q11EdgeS003G004082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F04AtanDown ^ 2) 3 2 q11EdgeS003G004082F04AtanH4 q11EdgeS003G004082F04AtanH3 q11EdgeS003G004082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ba3192096b384684 : q11EdgeS003G004082F04AtanH2 = N3.frac (1223553661283561214507436805338345086211139928016326177326284252770004969693) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F04AtanH2_exact : hsum (-q11EdgeS003G004082F04AtanDown ^ 2) 2 4 = q11EdgeS003G004082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34718706739 : Int) * (34718706739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1205388597628684014121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04AtanDown ^ 2) = (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) := pow_two q11EdgeS003G004082F04AtanDown
  have hBridge8 : (q11EdgeS003G004082F04AtanDown ^ 2) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F04AtanDown ^ 2)) = N3.frac (-1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F04AtanH2 = N3.frac (1223553661283561214507436805338345086211139928016326177326284252770004969693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba3192096b384684
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F04AtanH3 = N3.frac (144576547276672316710176786620936056753554584951215) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_88126b8f21d7284e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1205388597628684014121 : Int) * (144576547276672316710176786620936056753554584951215 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-174270921571825178757672535299489051461282503695552130397768945156107015 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH3) = N3.frac (-174270921571825178757672535299489051461282503695552130397768945156107015) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-174270921571825178757672535299489051461282503695552130397768945156107015 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223553661283561214507436805338345086211139928016326177326284252770004969693 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH3)) = N3.frac (1223553661283561214507436805338345086211139928016326177326284252770004969693) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223553661283561214507436805338345086211139928016326177326284252770004969693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223553661283561214507436805338345086211139928016326177326284252770004969693 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH3)) = q11EdgeS003G004082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F04AtanDown ^ 2) 2 3 q11EdgeS003G004082F04AtanH3 q11EdgeS003G004082F04AtanH2 q11EdgeS003G004082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bf7eaa34c3b7a732 : q11EdgeS003G004082F04AtanH1 = N3.frac (2465590168856753111467463139679413181161766986047969333627958831118009413983345644748068496222710427) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F04AtanH1_exact : hsum (-q11EdgeS003G004082F04AtanDown ^ 2) 1 5 = q11EdgeS003G004082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34718706739 : Int) * (34718706739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1205388597628684014121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04AtanDown ^ 2) = (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) := pow_two q11EdgeS003G004082F04AtanDown
  have hBridge8 : (q11EdgeS003G004082F04AtanDown ^ 2) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F04AtanDown ^ 2)) = N3.frac (-1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F04AtanH1 = N3.frac (2465590168856753111467463139679413181161766986047969333627958831118009413983345644748068496222710427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf7eaa34c3b7a732
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F04AtanH2 = N3.frac (1223553661283561214507436805338345086211139928016326177326284252770004969693) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba3192096b384684
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1205388597628684014121 : Int) * (1223553661283561214507436805338345086211139928016326177326284252770004969693 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-1474857631898033698786930946419511204356737273964615660874225916654369293294190528452714189034853 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH2) = N3.frac (-1474857631898033698786930946419511204356737273964615660874225916654369293294190528452714189034853) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-1474857631898033698786930946419511204356737273964615660874225916654369293294190528452714189034853 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2465590168856753111467463139679413181161766986047969333627958831118009413983345644748068496222710427 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH2)) = N3.frac (2465590168856753111467463139679413181161766986047969333627958831118009413983345644748068496222710427) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2465590168856753111467463139679413181161766986047969333627958831118009413983345644748068496222710427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2465590168856753111467463139679413181161766986047969333627958831118009413983345644748068496222710427 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH2)) = q11EdgeS003G004082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F04AtanDown ^ 2) 1 4 q11EdgeS003G004082F04AtanH2 q11EdgeS003G004082F04AtanH1 q11EdgeS003G004082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_cd9601e656168fb0 : q11EdgeS003G004082F04AtanH0 = N3.frac (8944523833295172951306218643237792740384668423824107693781431947035402978349457560918994097804374174660298936249321102608173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F04AtanH0_exact : hsum (-q11EdgeS003G004082F04AtanDown ^ 2) 0 6 = q11EdgeS003G004082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34718706739 : Int) * (34718706739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1205388597628684014121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F04AtanDown ^ 2) = (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) := pow_two q11EdgeS003G004082F04AtanDown
  have hBridge8 : (q11EdgeS003G004082F04AtanDown ^ 2) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F04AtanDown ^ 2)) = N3.frac (-1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F04AtanH0 = N3.frac (8944523833295172951306218643237792740384668423824107693781431947035402978349457560918994097804374174660298936249321102608173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd9601e656168fb0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F04AtanH1 = N3.frac (2465590168856753111467463139679413181161766986047969333627958831118009413983345644748068496222710427) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bf7eaa34c3b7a732
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1205388597628684014121 : Int) * (2465590168856753111467463139679413181161766986047969333627958831118009413983345644748068496222710427 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-2971994275965311851541287752643404167762148329151778176802723377941031938897178472727051311303411265105554636248961939667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH1) = N3.frac (-2971994275965311851541287752643404167762148329151778176802723377941031938897178472727051311303411265105554636248961939667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-2971994275965311851541287752643404167762148329151778176802723377941031938897178472727051311303411265105554636248961939667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8944523833295172951306218643237792740384668423824107693781431947035402978349457560918994097804374174660298936249321102608173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH1)) = N3.frac (8944523833295172951306218643237792740384668423824107693781431947035402978349457560918994097804374174660298936249321102608173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8944523833295172951306218643237792740384668423824107693781431947035402978349457560918994097804374174660298936249321102608173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8944523833295172951306218643237792740384668423824107693781431947035402978349457560918994097804374174660298936249321102608173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082F04AtanDown ^ 2)) * q11EdgeS003G004082F04AtanH1)) = q11EdgeS003G004082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F04AtanDown ^ 2) 0 5 q11EdgeS003G004082F04AtanH1 q11EdgeS003G004082F04AtanH0 q11EdgeS003G004082F04AtanH1_exact hBridge33
theorem q11EdgeS003G004082F04AtanP0_exact : (q11EdgeS003G004082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G004082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9e78b16708744207 : q11EdgeS003G004082F04AtanP1 = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F04AtanP1_exact : (q11EdgeS003G004082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G004082F04AtanP1 = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e78b16708744207
  have hBridge2 : q11EdgeS003G004082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34718706739 : Int) * (34718706739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1205388597628684014121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F04AtanDown ^ 2) = (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) := pow_two q11EdgeS003G004082F04AtanDown
  have hBridge10 : (q11EdgeS003G004082F04AtanDown ^ 2) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1205388597628684014121 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1205388597628684014121 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F04AtanP0 * (q11EdgeS003G004082F04AtanDown ^ 2)) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1205388597628684014121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1205388597628684014121 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F04AtanP0 * (q11EdgeS003G004082F04AtanDown ^ 2)) = q11EdgeS003G004082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F04AtanDown ^ 2) 0 q11EdgeS003G004082F04AtanP0 q11EdgeS003G004082F04AtanP1 q11EdgeS003G004082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f64308354300a487 : q11EdgeS003G004082F04AtanP2 = N3.frac (1452961671293245492870524346085293727402641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F04AtanP2_exact : (q11EdgeS003G004082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G004082F04AtanP2 = N3.frac (1452961671293245492870524346085293727402641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f64308354300a487
  have hBridge2 : q11EdgeS003G004082F04AtanP1 = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9e78b16708744207
  have hBridge3 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34718706739 : Int) * (34718706739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1205388597628684014121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F04AtanDown ^ 2) = (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) := pow_two q11EdgeS003G004082F04AtanDown
  have hBridge10 : (q11EdgeS003G004082F04AtanDown ^ 2) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1205388597628684014121 : Int) * (1205388597628684014121 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1452961671293245492870524346085293727402641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F04AtanP1 * (q11EdgeS003G004082F04AtanDown ^ 2)) = N3.frac (1452961671293245492870524346085293727402641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1452961671293245492870524346085293727402641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1452961671293245492870524346085293727402641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F04AtanP1 * (q11EdgeS003G004082F04AtanDown ^ 2)) = q11EdgeS003G004082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F04AtanDown ^ 2) 1 q11EdgeS003G004082F04AtanP1 q11EdgeS003G004082F04AtanP2 q11EdgeS003G004082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_62ef4fd93a07698c : q11EdgeS003G004082F04AtanP3 = N3.frac (1751383431368394136100369353953826981225730981873511679096693561) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F04AtanP3_exact : (q11EdgeS003G004082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G004082F04AtanP3 = N3.frac (1751383431368394136100369353953826981225730981873511679096693561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62ef4fd93a07698c
  have hBridge2 : q11EdgeS003G004082F04AtanP2 = N3.frac (1452961671293245492870524346085293727402641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f64308354300a487
  have hBridge3 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34718706739 : Int) * (34718706739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1205388597628684014121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F04AtanDown ^ 2) = (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) := pow_two q11EdgeS003G004082F04AtanDown
  have hBridge10 : (q11EdgeS003G004082F04AtanDown ^ 2) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1452961671293245492870524346085293727402641 : Int) * (1205388597628684014121 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1751383431368394136100369353953826981225730981873511679096693561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F04AtanP2 * (q11EdgeS003G004082F04AtanDown ^ 2)) = N3.frac (1751383431368394136100369353953826981225730981873511679096693561) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1751383431368394136100369353953826981225730981873511679096693561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1751383431368394136100369353953826981225730981873511679096693561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F04AtanP2 * (q11EdgeS003G004082F04AtanDown ^ 2)) = q11EdgeS003G004082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F04AtanDown ^ 2) 2 q11EdgeS003G004082F04AtanP2 q11EdgeS003G004082F04AtanP3 q11EdgeS003G004082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_75b3736988f160fe : q11EdgeS003G004082F04AtanP4 = N3.frac (2111097618247261163754744200157418110474852617586852932826191690329808032228133774881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F04AtanP4_exact : (q11EdgeS003G004082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G004082F04AtanP4 = N3.frac (2111097618247261163754744200157418110474852617586852932826191690329808032228133774881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75b3736988f160fe
  have hBridge2 : q11EdgeS003G004082F04AtanP3 = N3.frac (1751383431368394136100369353953826981225730981873511679096693561) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_62ef4fd93a07698c
  have hBridge3 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34718706739 : Int) * (34718706739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1205388597628684014121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F04AtanDown ^ 2) = (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) := pow_two q11EdgeS003G004082F04AtanDown
  have hBridge10 : (q11EdgeS003G004082F04AtanDown ^ 2) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1751383431368394136100369353953826981225730981873511679096693561 : Int) * (1205388597628684014121 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2111097618247261163754744200157418110474852617586852932826191690329808032228133774881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F04AtanP3 * (q11EdgeS003G004082F04AtanDown ^ 2)) = N3.frac (2111097618247261163754744200157418110474852617586852932826191690329808032228133774881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2111097618247261163754744200157418110474852617586852932826191690329808032228133774881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2111097618247261163754744200157418110474852617586852932826191690329808032228133774881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F04AtanP3 * (q11EdgeS003G004082F04AtanDown ^ 2)) = q11EdgeS003G004082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F04AtanDown ^ 2) 3 q11EdgeS003G004082F04AtanP3 q11EdgeS003G004082F04AtanP4 q11EdgeS003G004082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_90ca7d70b2cf97ad : q11EdgeS003G004082F04AtanP5 = N3.frac (2544692997516321058111888968265199891440182698283467563395065308624557532328758846912653709177763639094601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F04AtanP5_exact : (q11EdgeS003G004082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G004082F04AtanP5 = N3.frac (2544692997516321058111888968265199891440182698283467563395065308624557532328758846912653709177763639094601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_90ca7d70b2cf97ad
  have hBridge2 : q11EdgeS003G004082F04AtanP4 = N3.frac (2111097618247261163754744200157418110474852617586852932826191690329808032228133774881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_75b3736988f160fe
  have hBridge3 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34718706739 : Int) * (34718706739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1205388597628684014121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F04AtanDown ^ 2) = (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) := pow_two q11EdgeS003G004082F04AtanDown
  have hBridge10 : (q11EdgeS003G004082F04AtanDown ^ 2) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2111097618247261163754744200157418110474852617586852932826191690329808032228133774881 : Int) * (1205388597628684014121 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (2544692997516321058111888968265199891440182698283467563395065308624557532328758846912653709177763639094601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F04AtanP4 * (q11EdgeS003G004082F04AtanDown ^ 2)) = N3.frac (2544692997516321058111888968265199891440182698283467563395065308624557532328758846912653709177763639094601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2544692997516321058111888968265199891440182698283467563395065308624557532328758846912653709177763639094601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (2544692997516321058111888968265199891440182698283467563395065308624557532328758846912653709177763639094601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F04AtanP4 * (q11EdgeS003G004082F04AtanDown ^ 2)) = q11EdgeS003G004082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F04AtanDown ^ 2) 4 q11EdgeS003G004082F04AtanP4 q11EdgeS003G004082F04AtanP5 q11EdgeS003G004082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c0e4aabecf9b4228 : q11EdgeS003G004082F04AtanP6 = N3.frac (3067343923671730533223205918502951286790457181530650761050249733172636104828583319973331776979468998280151632644547482738860721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F04AtanP6_exact : (q11EdgeS003G004082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G004082F04AtanP6 = N3.frac (3067343923671730533223205918502951286790457181530650761050249733172636104828583319973331776979468998280151632644547482738860721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c0e4aabecf9b4228
  have hBridge2 : q11EdgeS003G004082F04AtanP5 = N3.frac (2544692997516321058111888968265199891440182698283467563395065308624557532328758846912653709177763639094601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_90ca7d70b2cf97ad
  have hBridge3 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34718706739 : Int) * (34718706739 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1205388597628684014121 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F04AtanDown ^ 2) = (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanDown) := pow_two q11EdgeS003G004082F04AtanDown
  have hBridge10 : (q11EdgeS003G004082F04AtanDown ^ 2) = N3.frac (1205388597628684014121) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2544692997516321058111888968265199891440182698283467563395065308624557532328758846912653709177763639094601 : Int) * (1205388597628684014121 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3067343923671730533223205918502951286790457181530650761050249733172636104828583319973331776979468998280151632644547482738860721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F04AtanP5 * (q11EdgeS003G004082F04AtanDown ^ 2)) = N3.frac (3067343923671730533223205918502951286790457181530650761050249733172636104828583319973331776979468998280151632644547482738860721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3067343923671730533223205918502951286790457181530650761050249733172636104828583319973331776979468998280151632644547482738860721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3067343923671730533223205918502951286790457181530650761050249733172636104828583319973331776979468998280151632644547482738860721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F04AtanP5 * (q11EdgeS003G004082F04AtanDown ^ 2)) = q11EdgeS003G004082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F04AtanDown ^ 2) 5 q11EdgeS003G004082F04AtanP5 q11EdgeS003G004082F04AtanP6 q11EdgeS003G004082F04AtanP5_exact hBridge19
def q11EdgeS003G004082F04AtanSeries : QI := ⟨((4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101 : Rat) / (45045 * 2 ^ 520)), ((4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G004082F04AtanShifted : QI := ⟨((4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101 : Rat) / (45045 * 2 ^ 520)), ((4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G004082F04AtanPositive : QI := ⟨((4539186562825320611084556299799367394751048669817110797418919116385784039094185170231537514885466807191575979769444847363169906777001303740918380697298039330221127165423343057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4539186562828002708804894182807343475689074334302783114494007927125546952254260991541290803770042043977625742814301548400292502638239566805084204596231451240181559079961405999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS003G004082F04AtanValue : QI := ⟨((1692401651581 : Rat) / 1099511627776), ((1692401651583 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_785973bb78509af9 : q11EdgeS003G004082F04AtanSeries.lo = N3.frac (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_742e5a9dfb2a6a04 : q11EdgeS003G004082F04AtanSeries.hi = N3.frac (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F04AtanSeries_exact : atser q11EdgeS003G004082F04AtanRatio = q11EdgeS003G004082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082F04AtanRatio q11EdgeS003G004082F04AtanDown q11EdgeS003G004082F04AtanUp q11EdgeS003G004082F04AtanH0 q11EdgeS003G004082F04AtanP6 q11EdgeS003G004082F04AtanSeries
    q11EdgeS003G004082F04AtanDown_exact q11EdgeS003G004082F04AtanUp_exact q11EdgeS003G004082F04AtanH0_exact q11EdgeS003G004082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F04AtanDown = N3.frac (34718706739) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082F04AtanUp = N3.frac (8679676685) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G004082F04AtanH0 = N3.frac (8944523833295172951306218643237792740384668423824107693781431947035402978349457560918994097804374174660298936249321102608173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cd9601e656168fb0
  have hBridge7 : q11EdgeS003G004082F04AtanP6 = N3.frac (3067343923671730533223205918502951286790457181530650761050249733172636104828583319973331776979468998280151632644547482738860721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_c0e4aabecf9b4228
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (34718706739 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34718706739 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G004082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (34718706739 : Int) * (8944523833295172951306218643237792740384668423824107693781431947035402978349457560918994097804374174660298936249321102608173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (310542299888171233720685732061587391595078465058502555938751149732607936456001983317272783416541950761456083713713835949297286411577847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanH0) = N3.frac (310542299888171233720685732061587391595078465058502555938751149732607936456001983317272783416541950761456083713713835949297286411577847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34718706739 : Int) * (3067343923671730533223205918502951286790457181530650761050249733172636104828583319973331776979468998280151632644547482738860721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (106494214153612412487608582713913099632080567429299150912730784128733752983106846150981107265699935375230679898238103080571169891365098819 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanP6) = N3.frac (106494214153612412487608582713913099632080567429299150912730784128733752983106846150981107265699935375230679898238103080571169891365098819) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (106494214153612412487608582713913099632080567429299150912730784128733752983106846150981107265699935375230679898238103080571169891365098819 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (106494214153612412487608582713913099632080567429299150912730784128733752983106846150981107265699935375230679898238103080571169891365098819 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanP6) / (13 : Rat)) = N3.frac (106494214153612412487608582713913099632080567429299150912730784128733752983106846150981107265699935375230679898238103080571169891365098819) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((310542299888171233720685732061587391595078465058502555938751149732607936456001983317272783416541950761456083713713835949297286411577847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (106494214153612412487608582713913099632080567429299150912730784128733752983106846150981107265699935375230679898238103080571169891365098819 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanH0) - ((q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanP6) / (13 : Rat))) = N3.frac (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((310542299888171233720685732061587391595078465058502555938751149732607936456001983317272783416541950761456083713713835949297286411577847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (106494214153612412487608582713913099632080567429299150912730784128733752983106846150981107265699935375230679898238103080571169891365098819 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4880493857425151870554386318342223210592555746665054044584022215073217096556236877846845499368089465426742670998083645696478928540669009099657309348360151287771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanH0) + ((q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanP6) / (13 : Rat))) = N3.frac (4880493857425151870554386318342223210592555746665054044584022215073217096556236877846845499368089465426742670998083645696478928540669009099657309348360151287771) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((8679676685 : Int) * 1099511627776 - (34718706739 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G004082F04AtanUp - q11EdgeS003G004082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((4880493857425151870554386318342223210592555746665054044584022215073217096556236877846845499368089465426742670998083645696478928540669009099657309348360151287771 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanH0) + ((q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G004082F04AtanUp - q11EdgeS003G004082F04AtanDown)) = N3.frac (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G004082F04AtanSeries.lo = N3.frac (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_785973bb78509af9
  have hBridge52 : q11EdgeS003G004082F04AtanSeries.hi = N3.frac (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_742e5a9dfb2a6a04
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanH0) - ((q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanP6) / (13 : Rat))) = q11EdgeS003G004082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanH0) + ((q11EdgeS003G004082F04AtanDown * q11EdgeS003G004082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G004082F04AtanUp - q11EdgeS003G004082F04AtanDown)) = q11EdgeS003G004082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_af287c19d6b58648 : q11EdgeS003G004082F04AtanShifted.lo = N3.frac (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_95f77e22d712f44f : q11EdgeS003G004082F04AtanShifted.hi = N3.frac (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F04AtanShifted_exact : atanS q11EdgeS003G004082F04AtanReduced = q11EdgeS003G004082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082F04AtanReduced q11EdgeS003G004082F04AtanRatio q11EdgeS003G004082F04AtanIndex q11EdgeS003G004082F04AtanSeries q11EdgeS003G004082F04AtanShifted
    q11EdgeS003G004082F04AtanIndex_exact q11EdgeS003G004082F04AtanRatio_exact q11EdgeS003G004082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F04AtanSeries.lo = N3.frac (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_785973bb78509af9
  have hBridge5 : q11EdgeS003G004082F04AtanSeries.hi = N3.frac (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_742e5a9dfb2a6a04
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G004082F04AtanSeries.lo) = N3.frac (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G004082F04AtanSeries.hi) = N3.frac (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G004082F04AtanShifted.lo = N3.frac (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af287c19d6b58648
  have hBridge17 : q11EdgeS003G004082F04AtanShifted.hi = N3.frac (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95f77e22d712f44f
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G004082F04AtanSeries.lo) = q11EdgeS003G004082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G004082F04AtanSeries.hi) = q11EdgeS003G004082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G004082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_76673fa9e22ed4c3 : q11EdgeS003G004082F04AtanPositive.lo = N3.frac (4539186562825320611084556299799367394751048669817110797418919116385784039094185170231537514885466807191575979769444847363169906777001303740918380697298039330221127165423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1ae9f2efc2eef0c8 : q11EdgeS003G004082F04AtanPositive.hi = N3.frac (4539186562828002708804894182807343475689074334302783114494007927125546952254260991541290803770042043977625742814301548400292502638239566805084204596231451240181559079961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F04AtanPositive_exact : atanP q11EdgeS003G004082F04AtanMagnitude = q11EdgeS003G004082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082F04AtanMagnitude q11EdgeS003G004082F04AtanReduced q11EdgeS003G004082F04AtanShifted q11EdgeS003G004082F04AtanPositive
    q11EdgeS003G004082F04AtanReduced_exact q11EdgeS003G004082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F04AtanMagnitude = N3.frac (8682881962481657610941) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (1 : Int) * 274174847175000000000 < (8682881962481657610941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8408707115306657610940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082F04AtanShifted.lo = N3.frac (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af287c19d6b58648
  have hBridge24 : q11EdgeS003G004082F04AtanShifted.hi = N3.frac (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_95f77e22d712f44f
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4880493857565771034003370188404807257808588922907499647920365840563667821802561747821981841726408653839237666838978049808842689868994463164130850159981992265691 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4539186562825320611084556299799367394751048669817110797418919116385784039094185170231537514885466807191575979769444847363169906777001303740918380697298039330221127165423343057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082F04AtanShifted.hi) = N3.frac (4539186562825320611084556299799367394751048669817110797418919116385784039094185170231537514885466807191575979769444847363169906777001303740918380697298039330221127165423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (4880493857425151869816381414257689192053428268457636264133703882788173980731012543834720591195159021600443597646783093546130316845878954751299102001200016472101 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4539186562828002708804894182807343475689074334302783114494007927125546952254260991541290803770042043977625742814301548400292502638239566805084204596231451240181559079961405999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082F04AtanShifted.lo) = N3.frac (4539186562828002708804894182807343475689074334302783114494007927125546952254260991541290803770042043977625742814301548400292502638239566805084204596231451240181559079961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082F04AtanPositive.lo = N3.frac (4539186562825320611084556299799367394751048669817110797418919116385784039094185170231537514885466807191575979769444847363169906777001303740918380697298039330221127165423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76673fa9e22ed4c3
  have hBridge46 : q11EdgeS003G004082F04AtanPositive.hi = N3.frac (4539186562828002708804894182807343475689074334302783114494007927125546952254260991541290803770042043977625742814301548400292502638239566805084204596231451240181559079961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ae9f2efc2eef0c8
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4539186562825320611084556299799367394751048669817110797418919116385784039094185170231537514885466807191575979769444847363169906777001303740918380697298039330221127165423343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4539186562825320611084556299799367394751048669817110797418919116385784039094185170231537514885466807191575979769444847363169906777001303740918380697298039330221127165423343057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082F04AtanShifted.hi) = q11EdgeS003G004082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4539186562828002708804894182807343475689074334302783114494007927125546952254260991541290803770042043977625742814301548400292502638239566805084204596231451240181559079961405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4539186562828002708804894182807343475689074334302783114494007927125546952254260991541290803770042043977625742814301548400292502638239566805084204596231451240181559079961405999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082F04AtanShifted.lo) = q11EdgeS003G004082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082F04AtanValue_exact : atanI q11EdgeS003G004082F04AtanArgument = q11EdgeS003G004082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082F04AtanArgument q11EdgeS003G004082F04AtanMagnitude q11EdgeS003G004082F04AtanPositive q11EdgeS003G004082F04AtanValue
    q11EdgeS003G004082F04AtanMagnitude_exact q11EdgeS003G004082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F04AtanArgument = N3.frac (8682881962481657610941) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (0 : Int) * 274174847175000000000 ≤ (8682881962481657610941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8682881962481657610941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082F04AtanPositive.lo = N3.frac (4539186562825320611084556299799367394751048669817110797418919116385784039094185170231537514885466807191575979769444847363169906777001303740918380697298039330221127165423343057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76673fa9e22ed4c3
  have hBridge10 : q11EdgeS003G004082F04AtanPositive.hi = N3.frac (4539186562828002708804894182807343475689074334302783114494007927125546952254260991541290803770042043977625742814301548400292502638239566805084204596231451240181559079961405999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1ae9f2efc2eef0c8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1692401651581 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4539186562825320611084556299799367394751048669817110797418919116385784039094185170231537514885466807191575979769444847363169906777001303740918380697298039330221127165423343057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1201234494800883663676179793462474605904694166146525811180174992272601700848445076686528742336145562554902291894565394359805053932419996114166278411306809280112748749737951232 rfl
  have hInt13 : (4539186562825320611084556299799367394751048669817110797418919116385784039094185170231537514885466807191575979769444847363169906777001303740918380697298039330221127165423343057 : Int) * 1099511627776 < ((1692401651581 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1747763103852750547018702804409509470327278653133671257665322201245205236332526229807809283840261492622331521835953473612398772489768154487577392093962029119887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS003G004082F04AtanPositive.lo) = N3.frac (1692401651581) 1099511627776 := root129_rdn_cert (1692401651581 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1692401651583 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4539186562828002708804894182807343475689074334302783114494007927125546952254260991541290803770042043977625742814301548400292502638239566805084204596231451240181559079961405999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1201234526490254019798929139032213863978324523838826258575389175705493107534420736641076693129948121767149940152099305048284472166094416216861247260137612985878453218101428223 rfl
  have hInt17 : (4539186562828002708804894182807343475689074334302783114494007927125546952254260991541290803770042043977625742814301548400292502638239566805084204596231451240181559079961405999 : Int) * 1099511627776 ≤ (1692401651583 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1747763072163380190895953458839770212253648295441370810270108017812313829646550569853261333046458933410083873578419562923919354256093734384882423245131225414121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS003G004082F04AtanPositive.hi) = N3.frac (1692401651583) 1099511627776 := root129_rup_cert (1692401651583 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082F04AtanValue.lo = N3.frac (1692401651581) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G004082F04AtanValue.hi = N3.frac (1692401651583) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1692401651581 : Int) * 1099511627776 = (1692401651581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082F04AtanPositive.lo) = q11EdgeS003G004082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1692401651583 : Int) * 1099511627776 = (1692401651583 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082F04AtanPositive.hi) = q11EdgeS003G004082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082F04 : EV := ⟨⟨((7402972385327 : Rat) / 1099511627776), ((925371548201 : Rat) / 137438953472)⟩, ⟨((4243182375883 : Rat) / 2199023255552), ((1060795593991 : Rat) / 549755813888)⟩, ⟨((1692401651581 : Rat) / 1099511627776), ((1692401651583 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G004082F04AtU_exact : edge q11EdgeS003G004082F04U q11EdgeS003G004082Y = q11EdgeS003G004082F04 := by
  refine q11Edge082_exact q11EdgeS003G004082F04U q11EdgeS003G004082Y q11EdgeS003G004082F04LogArgument q11EdgeS003G004082F04AtanArgument q11EdgeS003G004082F04LogValue q11EdgeS003G004082F04AtanValue q11EdgeS003G004082F04
    q11EdgeS003G004082F04LogArgument_exact q11EdgeS003G004082F04AtanArgument_exact q11EdgeS003G004082F04LogValue_exact q11EdgeS003G004082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F04U = N3.frac (8682881962481657610941) (1261467645059924045000) := rfl
  have hBridge5 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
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
  have hInt17 : 0 < (1261467645059924045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1261467645059924044999 rfl
  have hInt18 : (0 : Int) * 1261467645059924045000 ≤ (8682881962481657610941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8682881962481657610941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082F04LogValue.lo = N3.frac (4243182375883) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G004082F04LogValue.hi = N3.frac (1060795593991) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (4243182375883 : Int) * (2199023255552 : Int) = (4243182375883 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F04LogValue.lo) = N3.frac (4243182375883) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1060795593991 : Int) * (549755813888 : Int) = (1060795593991 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F04LogValue.hi) = N3.frac (1060795593991) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082F04AtanValue.lo = N3.frac (1692401651581) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G004082F04AtanValue.hi = N3.frac (1692401651583) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((4243182375883 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (2044159120331 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F04LogValue.lo) - (1 : Rat)) = N3.frac (2044159120331) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8682881962481657610941 : Int) * (2044159120331 : Int) * (2773996687613188983561744547840000 : Int) = (17749192354364412167703885601141471 : Int) * 1261467645059924045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F04LogValue.lo) - (1 : Rat))) = N3.frac (17749192354364412167703885601141471) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (1692401651581 : Int) * (4334369824395607786815225856 : Int) = (1450043638065432100417734375 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082F04AtanValue.lo) = N3.frac (1450043638065432100417734375) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((17749192354364412167703885601141471 : Int) * 4334369824395607786815225856 + (1450043638065432100417734375 : Int) * 2773996687613188983561744547840000) * (2773996687613188983561744547840000 : Int) = (18677220282726288711971235601141471 : Int) * 2773996687613188983561744547840000 * 4334369824395607786815225856 := rfl
  have hBridge57 : ((q11EdgeS003G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F04AtanValue.lo)) = N3.frac (18677220282726288711971235601141471) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1060795593991 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (511039780103 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F04LogValue.hi) - (1 : Rat)) = N3.frac (511039780103) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (693499171903297245890436136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8682881962481657610941 : Int) * (511039780103 : Int) * (693499171903297245890436136960000 : Int) = (4437298088766931401666224966906923 : Int) * 1261467645059924045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS003G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F04LogValue.hi) - (1 : Rat))) = N3.frac (4437298088766931401666224966906923) (693499171903297245890436136960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (1692401651583 : Int) * (4334369824395607786815225856 : Int) = (1450043638067145693212578125 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082F04AtanValue.hi) = N3.frac (1450043638067145693212578125) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (693499171903297245890436136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (693499171903297245890436136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4437298088766931401666224966906923 : Int) * 4334369824395607786815225856 + (1450043638067145693212578125 : Int) * 693499171903297245890436136960000) * (693499171903297245890436136960000 : Int) = (4669305070857674712580237466906923 : Int) * 693499171903297245890436136960000 * 4334369824395607786815225856 := rfl
  have hBridge77 : ((q11EdgeS003G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F04AtanValue.hi)) = N3.frac (4669305070857674712580237466906923) (693499171903297245890436136960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2773996687613188983561744547840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7402972385327 : Int) * 2773996687613188983561744547840000 ≤ (18677220282726288711971235601141471 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2298112823501045792538797325418496 rfl
  have hInt80 : (18677220282726288711971235601141471 : Int) * 1099511627776 < ((7402972385327 : Int)+1) * 2773996687613188983561744547840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 475883864112143191022947222421503 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F04AtanValue.lo))) = N3.frac (7402972385327) 1099511627776 := root129_rdn_cert (7402972385327 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (693499171903297245890436136960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7402972385608 : Int)-1) * 693499171903297245890436136960000 < (4669305070857674712580237466906923 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21544532654956471001254878773247 rfl
  have hInt84 : (4669305070857674712580237466906923 : Int) * 1099511627776 ≤ (7402972385608 : Int) * 693499171903297245890436136960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 671954639248340774889181258186752 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F04AtanValue.hi))) = N3.frac (7402972385608) 1099511627776 := root129_rup_cert (7402972385608 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082F04.g.lo = N3.frac (7402972385327) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7402972385327 : Int) * 1099511627776 = (7402972385327 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F04AtanValue.lo))) = q11EdgeS003G004082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082F04.g.hi = N3.frac (925371548201) (137438953472) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7402972385608 : Int) * 137438953472 = (925371548201 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F04AtanValue.hi))) = q11EdgeS003G004082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082F04.l.lo = N3.frac (4243182375883) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4243182375883 : Int) * 2199023255552 = (4243182375883 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F04LogValue.lo) = q11EdgeS003G004082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082F04.l.hi = N3.frac (1060795593991) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1060795593991 : Int) * 549755813888 = (1060795593991 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F04LogValue.hi) = q11EdgeS003G004082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082F04.a.lo = N3.frac (1692401651581) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1692401651581 : Int) * 1099511627776 = (1692401651581 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G004082F04AtanValue.lo = q11EdgeS003G004082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082F04.a.hi = N3.frac (1692401651583) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1692401651583 : Int) * 1099511627776 = (1692401651583 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G004082F04AtanValue.hi = q11EdgeS003G004082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082F04_exact : edge (q11EdgeS003G004082X + frequencyEdge 4) q11EdgeS003G004082Y = q11EdgeS003G004082F04 := by
  rw [q11EdgeS003G004082F04U_exact]
  exact q11EdgeS003G004082F04AtU_exact

end Li2Lean.P0.Q11Data
end
