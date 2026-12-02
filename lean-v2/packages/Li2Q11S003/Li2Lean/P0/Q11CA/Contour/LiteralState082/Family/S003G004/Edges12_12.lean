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
def q11EdgeS003G004082F03U : Rat := ((7421414317421733565941 : Rat) / 1261467645059924045000)
def q11EdgeS003G004082F03LogArgument : Rat := ((55152562317655730143126486155235311795215481 : Rat) / 1591300619533030512853638941169162025000000)
def q11EdgeS003G004082F03AtanArgument : Rat := ((2473804772473911188647 : Rat) / 91391615725000000000)
theorem q11EdgeS003G004082F03U_exact : q11EdgeS003G004082X + frequencyEdge 3 = q11EdgeS003G004082F03U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 2 + (7 : Int) * 1261467645059924045000) * (1261467645059924045000 : Int) = (7421414317421733565941 : Int) * 1261467645059924045000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G004082X + frequencyEdge 3) = N3.frac (7421414317421733565941) (1261467645059924045000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082F03U = N3.frac (7421414317421733565941) (1261467645059924045000) := rfl
  have hInt9 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (7421414317421733565941 : Int) * 1261467645059924045000 = (7421414317421733565941 : Int) * 1261467645059924045000 := rfl
  have hBridge12 : (q11EdgeS003G004082X + frequencyEdge 3) = q11EdgeS003G004082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082F03LogArgument_exact : q11EdgeS003G004082F03U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082F03LogArgument := by
  have hBridge1 : q11EdgeS003G004082F03U = N3.frac (7421414317421733565941) (1261467645059924045000) := rfl
  have hInt2 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (7421414317421733565941 : Int) * (7421414317421733565941 : Int) * (1591300619533030512853638941169162025000000 : Int) = (55077390470832295537645861155235311795215481 : Int) * 1261467645059924045000 * 1261467645059924045000 := rfl
  have hBridge6 : (q11EdgeS003G004082F03U * q11EdgeS003G004082F03U) = N3.frac (55077390470832295537645861155235311795215481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03U ^ 2) = (q11EdgeS003G004082F03U * q11EdgeS003G004082F03U) := pow_two q11EdgeS003G004082F03U
  have hBridge8 : (q11EdgeS003G004082F03U ^ 2) = N3.frac (55077390470832295537645861155235311795215481) (1591300619533030512853638941169162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((55077390470832295537645861155235311795215481 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 1591300619533030512853638941169162025000000) * (1591300619533030512853638941169162025000000 : Int) = (55152562317655730143126486155235311795215481 : Int) * 1591300619533030512853638941169162025000000 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082F03U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (55152562317655730143126486155235311795215481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082F03LogArgument = N3.frac (55152562317655730143126486155235311795215481) (1591300619533030512853638941169162025000000) := rfl
  have hInt23 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (55152562317655730143126486155235311795215481 : Int) * 1591300619533030512853638941169162025000000 = (55152562317655730143126486155235311795215481 : Int) * 1591300619533030512853638941169162025000000 := rfl
  have hBridge26 : ((q11EdgeS003G004082F03U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082F03AtanArgument_exact : q11EdgeS003G004082F03U / q11EdgeS003G004082Y = q11EdgeS003G004082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G004082F03U = N3.frac (7421414317421733565941) (1261467645059924045000) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (7421414317421733565941 : Int) * 252293529011984809 * (91391615725000000000 : Int) = (2473804772473911188647 : Int) * 1261467645059924045000 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082F03U / q11EdgeS003G004082Y) = N3.frac (2473804772473911188647) (91391615725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082F03AtanArgument = N3.frac (2473804772473911188647) (91391615725000000000) := rfl
  have hInt10 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2473804772473911188647 : Int) * 91391615725000000000 = (2473804772473911188647 : Int) * 91391615725000000000 := rfl
  have hBridge13 : (q11EdgeS003G004082F03U / q11EdgeS003G004082Y) = q11EdgeS003G004082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082F03LogK : Int := 5
def q11EdgeS003G004082F03LogDown : Rat := ((297716784041 : Rat) / 274877906944)
def q11EdgeS003G004082F03LogUp : Rat := ((1190867136165 : Rat) / 1099511627776)
def q11EdgeS003G004082F03LogY : Rat := ((22838877097 : Rat) / 572594690985)
theorem q11EdgeS003G004082F03LogK_exact : logRed q11EdgeS003G004082F03LogArgument = q11EdgeS003G004082F03LogK := by
  have hBridge1 : q11EdgeS003G004082F03LogArgument = N3.frac (55152562317655730143126486155235311795215481) (1591300619533030512853638941169162025000000) := rfl
  have hInt2 : (1591300619533030512853638941169162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-778705265620604611279650746666095880817079 : Int) * 55152562317655730143126486155235311795215481 + (26988986343655221556813110230166883470085966 : Int) * 1591300619533030512853638941169162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082F03LogArgument.num = (55152562317655730143126486155235311795215481 : Int) ∧ q11EdgeS003G004082F03LogArgument.den = (1591300619533030512853638941169162025000000 : Nat) := N3.canonical hInt2 (-778705265620604611279650746666095880817079) (26988986343655221556813110230166883470085966) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 55152562317655730143126486155235311795215481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (55152562317655730143126486155235311795215481 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 55152562317655730143126486155235311795215481 = 145 := N3.log2 hInt5 hInt6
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
  have hInt21 : (55152562317655730143126486155235311795215481 : Int) * 1 * (50921619825056976411316446117413184800000000 : Int) = (55152562317655730143126486155235311795215481 : Int) * 1591300619533030512853638941169162025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082F03LogArgument / pow2z (5 : Int)) = N3.frac (55152562317655730143126486155235311795215481) (50921619825056976411316446117413184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (50921619825056976411316446117413184800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50921619825056976411316446117413184799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (55152562317655730143126486155235311795215481 : Int) * 3 ≤ (4 : Int) * 50921619825056976411316446117413184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38228792347260715215886326003946803814353557 rfl
  have hBridge42 : (q11EdgeS003G004082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (50921619825056976411316446117413184800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50921619825056976411316446117413184799999999 rfl
  have hInt45 : (2 : Int) * 50921619825056976411316446117413184800000000 ≤ (55152562317655730143126486155235311795215481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63614447302853237606746566230879565785646443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G004082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G004082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 55152562317655730143126486155235311795215481 : Int) - (Nat.log2 1591300619533030512853638941169162025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G004082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G004082F03LogDown_exact : rdn (q11EdgeS003G004082F03LogArgument / pow2z q11EdgeS003G004082F03LogK) = q11EdgeS003G004082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G004082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G004082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F03LogArgument = N3.frac (55152562317655730143126486155235311795215481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50921619825056976411316446117413184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55152562317655730143126486155235311795215481 : Int) * 1 * (50921619825056976411316446117413184800000000 : Int) = (55152562317655730143126486155235311795215481 : Int) * 1591300619533030512853638941169162025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F03LogArgument / pow2z q11EdgeS003G004082F03LogK) = N3.frac (55152562317655730143126486155235311795215481) (50921619825056976411316446117413184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50921619825056976411316446117413184800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1190867136164 : Int) * 50921619825056976411316446117413184800000000 ≤ (55152562317655730143126486155235311795215481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5362846969473941403849221601771175784800256 rfl
  have hInt18 : (55152562317655730143126486155235311795215481 : Int) * 1099511627776 < ((1190867136164 : Int)+1) * 50921619825056976411316446117413184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45558772855583035007467224515642009015199743 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082F03LogArgument / pow2z q11EdgeS003G004082F03LogK)) = N3.frac (1190867136164) 1099511627776 := root129_rdn_cert (1190867136164 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082F03LogDown = N3.frac (297716784041) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1190867136164 : Int) * 274877906944 = (297716784041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082F03LogArgument / pow2z q11EdgeS003G004082F03LogK)) = q11EdgeS003G004082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082F03LogUp_exact : rup (q11EdgeS003G004082F03LogArgument / pow2z q11EdgeS003G004082F03LogK) = q11EdgeS003G004082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G004082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G004082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F03LogArgument = N3.frac (55152562317655730143126486155235311795215481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50921619825056976411316446117413184800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (55152562317655730143126486155235311795215481 : Int) * 1 * (50921619825056976411316446117413184800000000 : Int) = (55152562317655730143126486155235311795215481 : Int) * 1591300619533030512853638941169162025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F03LogArgument / pow2z q11EdgeS003G004082F03LogK) = N3.frac (55152562317655730143126486155235311795215481) (50921619825056976411316446117413184800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50921619825056976411316446117413184800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1190867136165 : Int)-1) * 50921619825056976411316446117413184800000000 < (55152562317655730143126486155235311795215481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5362846969473941403849221601771175784800255 rfl
  have hInt18 : (55152562317655730143126486155235311795215481 : Int) * 1099511627776 ≤ (1190867136165 : Int) * 50921619825056976411316446117413184800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45558772855583035007467224515642009015199744 rfl
  have hBridge19 : (rup (q11EdgeS003G004082F03LogArgument / pow2z q11EdgeS003G004082F03LogK)) = N3.frac (1190867136165) 1099511627776 := root129_rup_cert (1190867136165 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082F03LogUp = N3.frac (1190867136165) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1190867136165 : Int) * 1099511627776 = (1190867136165 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082F03LogArgument / pow2z q11EdgeS003G004082F03LogK)) = q11EdgeS003G004082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082F03LogY_exact : logCoordinate q11EdgeS003G004082F03LogDown = q11EdgeS003G004082F03LogY := by
  have hBridge1 : q11EdgeS003G004082F03LogDown = N3.frac (297716784041) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((297716784041 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (22838877097 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082F03LogDown - (1 : Rat)) = N3.frac (22838877097) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((297716784041 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (572594690985 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082F03LogDown + (1 : Rat)) = N3.frac (572594690985) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22838877097 : Int) * 274877906944 * (572594690985 : Int) = (22838877097 : Int) * 274877906944 * (572594690985 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082F03LogDown - (1 : Rat)) / (q11EdgeS003G004082F03LogDown + (1 : Rat))) = N3.frac (22838877097) (572594690985) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082F03LogDown = ((q11EdgeS003G004082F03LogDown - (1 : Rat)) / (q11EdgeS003G004082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082F03LogDown = N3.frac (22838877097) (572594690985) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hInt23 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22838877097 : Int) * 572594690985 = (22838877097 : Int) * 572594690985 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082F03LogDown = q11EdgeS003G004082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082F03LogH0 : Rat := ((97291099623139315625102312922956098117480676347213610437426965387078373945959838487679053686152569123554159909425520756 : Rat) / 97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375)
def q11EdgeS003G004082F03LogH1 : Rat := ((98955876072409532225870744911294493233234415460502219972517178473782927176828567661525882018309 : Rat) / 296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375)
def q11EdgeS003G004082F03LogH2 : Rat := ((181124510962653350703715861154526443390278626270779809911508097476866976 : Rat) / 904593311722237507834244542383816677829230520990216605153887720286109375)
def q11EdgeS003G004082F03LogH3 : Rat := ((394637599895009842492040118254841770567814167389 : Rat) / 2759044711142298647845718218669869890516219799375)
def q11EdgeS003G004082F03LogH4 : Rat := ((133748370753694477159228 : Rat) / 1202170493862094680990825)
def q11EdgeS003G004082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082F03LogP1 : Rat := ((521614307051871147409 : Rat) / 327864680144207640270225)
def q11EdgeS003G004082F03LogP2 : Rat := ((272081485321203714220771377059526207413281 : Rat) / 107495248486063583682300709818306619111021550625)
def q11EdgeS003G004082F03LogP3 : Rat := ((141921595427463526631449534424004402097359436283700007335338929 : Rat) / 35243895261905357448087449703265584850489500817800646954047573517640625)
def q11EdgeS003G004082F03LogP4 : Rat := ((74028334654592392208578014260920616380415441136289874811246678284882949881135184961 : Rat) / 11555228447080555179653143407070754783754649409561733841318409042344286718487958453179437890625)
def q11EdgeS003G004082F03LogP5 : Rat := ((38614238483059229688660765439207317747287966180720804968625446455309500978740824666343959234368510916049 : Rat) / 3788551278795315385336183733613261607271190864737809847949422167040797798606701320728949122044106432744022978994140625)
def q11EdgeS003G004082F03LogP6 : Rat := ((20141739248676636190445656775120187415972309015777195347923694603752581976733512646930005611145532154639450121797203302867041 : Rat) / 1242132153232154904270140316329803023457482044589014202117042283347057393419662413719241541410972598421593456999763576585393202858066650390625)
theorem q11EdgeS003G004082F03LogH6_exact : hsum (q11EdgeS003G004082F03LogY ^ 2) 6 0 = q11EdgeS003G004082F03LogH6 := by
  have hBridge1 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hInt2 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22838877097 : Int) * (22838877097 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 572594690985 * 572594690985 := rfl
  have hBridge6 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03LogY ^ 2) = (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) := pow_two q11EdgeS003G004082F03LogY
  have hBridge8 : (q11EdgeS003G004082F03LogY ^ 2) = N3.frac (521614307051871147409) (327864680144207640270225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082F03LogH5_exact : hsum (q11EdgeS003G004082F03LogY ^ 2) 5 1 = q11EdgeS003G004082F03LogH5 := by
  have hBridge1 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hInt2 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22838877097 : Int) * (22838877097 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 572594690985 * 572594690985 := rfl
  have hBridge6 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03LogY ^ 2) = (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) := pow_two q11EdgeS003G004082F03LogY
  have hBridge8 : (q11EdgeS003G004082F03LogY ^ 2) = N3.frac (521614307051871147409) (327864680144207640270225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (521614307051871147409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 327864680144207640270225 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH6)) = q11EdgeS003G004082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F03LogY ^ 2) 5 0 q11EdgeS003G004082F03LogH6 q11EdgeS003G004082F03LogH5 q11EdgeS003G004082F03LogH6_exact hBridge32
theorem q11EdgeS003G004082F03LogH4_exact : hsum (q11EdgeS003G004082F03LogY ^ 2) 4 2 = q11EdgeS003G004082F03LogH4 := by
  have hBridge1 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hInt2 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22838877097 : Int) * (22838877097 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 572594690985 * 572594690985 := rfl
  have hBridge6 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03LogY ^ 2) = (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) := pow_two q11EdgeS003G004082F03LogY
  have hBridge8 : (q11EdgeS003G004082F03LogY ^ 2) = N3.frac (521614307051871147409) (327864680144207640270225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F03LogH4 = N3.frac (133748370753694477159228) (1202170493862094680990825) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3606511481586284042972475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (521614307051871147409 : Int) * (1 : Int) * (3606511481586284042972475 : Int) = (521614307051871147409 : Int) * 327864680144207640270225 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH5) = N3.frac (521614307051871147409) (3606511481586284042972475) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3606511481586284042972475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1202170493862094680990825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3606511481586284042972475 + (521614307051871147409 : Int) * 9) * (1202170493862094680990825 : Int) = (133748370753694477159228 : Int) * 9 * 3606511481586284042972475 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH5)) = N3.frac (133748370753694477159228) (1202170493862094680990825) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1202170493862094680990825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1202170493862094680990825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (133748370753694477159228 : Int) * 1202170493862094680990825 = (133748370753694477159228 : Int) * 1202170493862094680990825 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH5)) = q11EdgeS003G004082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F03LogY ^ 2) 4 1 q11EdgeS003G004082F03LogH5 q11EdgeS003G004082F03LogH4 q11EdgeS003G004082F03LogH5_exact hBridge32
theorem q11EdgeS003G004082F03LogH3_exact : hsum (q11EdgeS003G004082F03LogY ^ 2) 3 3 = q11EdgeS003G004082F03LogH3 := by
  have hBridge1 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hInt2 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22838877097 : Int) * (22838877097 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 572594690985 * 572594690985 := rfl
  have hBridge6 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03LogY ^ 2) = (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) := pow_two q11EdgeS003G004082F03LogY
  have hBridge8 : (q11EdgeS003G004082F03LogY ^ 2) = N3.frac (521614307051871147409) (327864680144207640270225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F03LogH3 = N3.frac (394637599895009842492040118254841770567814167389) (2759044711142298647845718218669869890516219799375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F03LogH4 = N3.frac (133748370753694477159228) (1202170493862094680990825) := rfl
  have hInt19 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1202170493862094680990825 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (394149244448899806835102602667124270073745685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (521614307051871147409 : Int) * (133748370753694477159228 : Int) * (394149244448899806835102602667124270073745685625 : Int) = (69765063730005093848216512531071499152640252 : Int) * 327864680144207640270225 * 1202170493862094680990825 := rfl
  have hBridge23 : ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH4) = N3.frac (69765063730005093848216512531071499152640252) (394149244448899806835102602667124270073745685625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (394149244448899806835102602667124270073745685625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2759044711142298647845718218669869890516219799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 394149244448899806835102602667124270073745685625 + (69765063730005093848216512531071499152640252 : Int) * 7) * (2759044711142298647845718218669869890516219799375 : Int) = (394637599895009842492040118254841770567814167389 : Int) * 7 * 394149244448899806835102602667124270073745685625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH4)) = N3.frac (394637599895009842492040118254841770567814167389) (2759044711142298647845718218669869890516219799375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2759044711142298647845718218669869890516219799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2759044711142298647845718218669869890516219799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (394637599895009842492040118254841770567814167389 : Int) * 2759044711142298647845718218669869890516219799375 = (394637599895009842492040118254841770567814167389 : Int) * 2759044711142298647845718218669869890516219799375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH4)) = q11EdgeS003G004082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F03LogY ^ 2) 3 2 q11EdgeS003G004082F03LogH4 q11EdgeS003G004082F03LogH3 q11EdgeS003G004082F03LogH4_exact hBridge32
theorem q11EdgeS003G004082F03LogH2_exact : hsum (q11EdgeS003G004082F03LogY ^ 2) 2 4 = q11EdgeS003G004082F03LogH2 := by
  have hBridge1 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hInt2 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22838877097 : Int) * (22838877097 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 572594690985 * 572594690985 := rfl
  have hBridge6 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03LogY ^ 2) = (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) := pow_two q11EdgeS003G004082F03LogY
  have hBridge8 : (q11EdgeS003G004082F03LogY ^ 2) = N3.frac (521614307051871147409) (327864680144207640270225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F03LogH2 = N3.frac (181124510962653350703715861154526443390278626270779809911508097476866976) (904593311722237507834244542383816677829230520990216605153887720286109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F03LogH3 = N3.frac (394637599895009842492040118254841770567814167389) (2759044711142298647845718218669869890516219799375) := rfl
  have hInt19 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2759044711142298647845718218669869890516219799375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (904593311722237507834244542383816677829230520990216605153887720286109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (521614307051871147409 : Int) * (394637599895009842492040118254841770567814167389 : Int) * (904593311722237507834244542383816677829230520990216605153887720286109375 : Int) = (205848618205849136866952677763107824432522072736488880730553419645101 : Int) * 327864680144207640270225 * 2759044711142298647845718218669869890516219799375 := rfl
  have hBridge23 : ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH3) = N3.frac (205848618205849136866952677763107824432522072736488880730553419645101) (904593311722237507834244542383816677829230520990216605153887720286109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (904593311722237507834244542383816677829230520990216605153887720286109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (904593311722237507834244542383816677829230520990216605153887720286109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 904593311722237507834244542383816677829230520990216605153887720286109375 + (205848618205849136866952677763107824432522072736488880730553419645101 : Int) * 5) * (904593311722237507834244542383816677829230520990216605153887720286109375 : Int) = (181124510962653350703715861154526443390278626270779809911508097476866976 : Int) * 5 * 904593311722237507834244542383816677829230520990216605153887720286109375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH3)) = N3.frac (181124510962653350703715861154526443390278626270779809911508097476866976) (904593311722237507834244542383816677829230520990216605153887720286109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (904593311722237507834244542383816677829230520990216605153887720286109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (904593311722237507834244542383816677829230520990216605153887720286109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181124510962653350703715861154526443390278626270779809911508097476866976 : Int) * 904593311722237507834244542383816677829230520990216605153887720286109375 = (181124510962653350703715861154526443390278626270779809911508097476866976 : Int) * 904593311722237507834244542383816677829230520990216605153887720286109375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH3)) = q11EdgeS003G004082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F03LogY ^ 2) 2 3 q11EdgeS003G004082F03LogH3 q11EdgeS003G004082F03LogH2 q11EdgeS003G004082F03LogH3_exact hBridge32
theorem q11EdgeS003G004082F03LogH1_exact : hsum (q11EdgeS003G004082F03LogY ^ 2) 1 5 = q11EdgeS003G004082F03LogH1 := by
  have hBridge1 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hInt2 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22838877097 : Int) * (22838877097 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 572594690985 * 572594690985 := rfl
  have hBridge6 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03LogY ^ 2) = (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) := pow_two q11EdgeS003G004082F03LogY
  have hBridge8 : (q11EdgeS003G004082F03LogY ^ 2) = N3.frac (521614307051871147409) (327864680144207640270225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F03LogH1 = N3.frac (98955876072409532225870744911294493233234415460502219972517178473782927176828567661525882018309) (296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F03LogH2 = N3.frac (181124510962653350703715861154526443390278626270779809911508097476866976) (904593311722237507834244542383816677829230520990216605153887720286109375) := rfl
  have hInt19 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (904593311722237507834244542383816677829230520990216605153887720286109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (521614307051871147409 : Int) * (181124510962653350703715861154526443390278626270779809911508097476866976 : Int) * (296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375 : Int) = (94477136275893466616073539689146750000192734251830441237456667059585251987145339879580065184 : Int) * 327864680144207640270225 * 904593311722237507834244542383816677829230520990216605153887720286109375 := rfl
  have hBridge23 : ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH2) = N3.frac (94477136275893466616073539689146750000192734251830441237456667059585251987145339879580065184) (296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375 + (94477136275893466616073539689146750000192734251830441237456667059585251987145339879580065184 : Int) * 3) * (296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375 : Int) = (98955876072409532225870744911294493233234415460502219972517178473782927176828567661525882018309 : Int) * 3 * 296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH2)) = N3.frac (98955876072409532225870744911294493233234415460502219972517178473782927176828567661525882018309) (296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (98955876072409532225870744911294493233234415460502219972517178473782927176828567661525882018309 : Int) * 296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375 = (98955876072409532225870744911294493233234415460502219972517178473782927176828567661525882018309 : Int) * 296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH2)) = q11EdgeS003G004082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F03LogY ^ 2) 1 4 q11EdgeS003G004082F03LogH2 q11EdgeS003G004082F03LogH1 q11EdgeS003G004082F03LogH2_exact hBridge32
theorem q11EdgeS003G004082F03LogH0_exact : hsum (q11EdgeS003G004082F03LogY ^ 2) 0 6 = q11EdgeS003G004082F03LogH0 := by
  have hBridge1 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hInt2 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (22838877097 : Int) * (22838877097 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 572594690985 * 572594690985 := rfl
  have hBridge6 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03LogY ^ 2) = (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) := pow_two q11EdgeS003G004082F03LogY
  have hBridge8 : (q11EdgeS003G004082F03LogY ^ 2) = N3.frac (521614307051871147409) (327864680144207640270225) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082F03LogH0 = N3.frac (97291099623139315625102312922956098117480676347213610437426965387078373945959838487679053686152569123554159909425520756) (97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082F03LogH1 = N3.frac (98955876072409532225870744911294493233234415460502219972517178473782927176828567661525882018309) (296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375) := rfl
  have hInt19 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (521614307051871147409 : Int) * (98955876072409532225870744911294493233234415460502219972517178473782927176828567661525882018309 : Int) * (97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375 : Int) = (51616800726220734806930426882383530853444152276491006725129766364563781721171255636026220353837349790903448575911381 : Int) * 327864680144207640270225 * 296584196808400916277764014114816039449702668178751168593839165420170025774524266964938905859375 := rfl
  have hBridge23 : ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH1) = N3.frac (51616800726220734806930426882383530853444152276491006725129766364563781721171255636026220353837349790903448575911381) (97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375 + (51616800726220734806930426882383530853444152276491006725129766364563781721171255636026220353837349790903448575911381 : Int) * 1) * (97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375 : Int) = (97291099623139315625102312922956098117480676347213610437426965387078373945959838487679053686152569123554159909425520756 : Int) * 1 * 97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH1)) = N3.frac (97291099623139315625102312922956098117480676347213610437426965387078373945959838487679053686152569123554159909425520756) (97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (97291099623139315625102312922956098117480676347213610437426965387078373945959838487679053686152569123554159909425520756 : Int) * 97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375 = (97291099623139315625102312922956098117480676347213610437426965387078373945959838487679053686152569123554159909425520756 : Int) * 97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082F03LogY ^ 2) * q11EdgeS003G004082F03LogH1)) = q11EdgeS003G004082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082F03LogY ^ 2) 0 5 q11EdgeS003G004082F03LogH1 q11EdgeS003G004082F03LogH0 q11EdgeS003G004082F03LogH1_exact hBridge32
theorem q11EdgeS003G004082F03LogP0_exact : (q11EdgeS003G004082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082F03LogP0 := by
  have hBridge1 : q11EdgeS003G004082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082F03LogP1_exact : (q11EdgeS003G004082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082F03LogP1 := by
  have hBridge1 : q11EdgeS003G004082F03LogP1 = N3.frac (521614307051871147409) (327864680144207640270225) := rfl
  have hBridge2 : q11EdgeS003G004082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hInt4 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22838877097 : Int) * (22838877097 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 572594690985 * 572594690985 := rfl
  have hBridge8 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F03LogY ^ 2) = (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) := pow_two q11EdgeS003G004082F03LogY
  have hBridge10 : (q11EdgeS003G004082F03LogY ^ 2) = N3.frac (521614307051871147409) (327864680144207640270225) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (521614307051871147409 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 1 * 327864680144207640270225 := rfl
  have hBridge15 : (q11EdgeS003G004082F03LogP0 * (q11EdgeS003G004082F03LogY ^ 2)) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (521614307051871147409 : Int) * 327864680144207640270225 = (521614307051871147409 : Int) * 327864680144207640270225 := rfl
  have hBridge19 : (q11EdgeS003G004082F03LogP0 * (q11EdgeS003G004082F03LogY ^ 2)) = q11EdgeS003G004082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F03LogY ^ 2) 0 q11EdgeS003G004082F03LogP0 q11EdgeS003G004082F03LogP1 q11EdgeS003G004082F03LogP0_exact hBridge19
theorem q11EdgeS003G004082F03LogP2_exact : (q11EdgeS003G004082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082F03LogP2 := by
  have hBridge1 : q11EdgeS003G004082F03LogP2 = N3.frac (272081485321203714220771377059526207413281) (107495248486063583682300709818306619111021550625) := rfl
  have hBridge2 : q11EdgeS003G004082F03LogP1 = N3.frac (521614307051871147409) (327864680144207640270225) := rfl
  have hBridge3 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hInt4 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22838877097 : Int) * (22838877097 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 572594690985 * 572594690985 := rfl
  have hBridge8 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F03LogY ^ 2) = (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) := pow_two q11EdgeS003G004082F03LogY
  have hBridge10 : (q11EdgeS003G004082F03LogY ^ 2) = N3.frac (521614307051871147409) (327864680144207640270225) := hBridge9.trans hBridge8
  have hInt11 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (107495248486063583682300709818306619111021550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (521614307051871147409 : Int) * (521614307051871147409 : Int) * (107495248486063583682300709818306619111021550625 : Int) = (272081485321203714220771377059526207413281 : Int) * 327864680144207640270225 * 327864680144207640270225 := rfl
  have hBridge15 : (q11EdgeS003G004082F03LogP1 * (q11EdgeS003G004082F03LogY ^ 2)) = N3.frac (272081485321203714220771377059526207413281) (107495248486063583682300709818306619111021550625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (107495248486063583682300709818306619111021550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (107495248486063583682300709818306619111021550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (272081485321203714220771377059526207413281 : Int) * 107495248486063583682300709818306619111021550625 = (272081485321203714220771377059526207413281 : Int) * 107495248486063583682300709818306619111021550625 := rfl
  have hBridge19 : (q11EdgeS003G004082F03LogP1 * (q11EdgeS003G004082F03LogY ^ 2)) = q11EdgeS003G004082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F03LogY ^ 2) 1 q11EdgeS003G004082F03LogP1 q11EdgeS003G004082F03LogP2 q11EdgeS003G004082F03LogP1_exact hBridge19
theorem q11EdgeS003G004082F03LogP3_exact : (q11EdgeS003G004082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082F03LogP3 := by
  have hBridge1 : q11EdgeS003G004082F03LogP3 = N3.frac (141921595427463526631449534424004402097359436283700007335338929) (35243895261905357448087449703265584850489500817800646954047573517640625) := rfl
  have hBridge2 : q11EdgeS003G004082F03LogP2 = N3.frac (272081485321203714220771377059526207413281) (107495248486063583682300709818306619111021550625) := rfl
  have hBridge3 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hInt4 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22838877097 : Int) * (22838877097 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 572594690985 * 572594690985 := rfl
  have hBridge8 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F03LogY ^ 2) = (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) := pow_two q11EdgeS003G004082F03LogY
  have hBridge10 : (q11EdgeS003G004082F03LogY ^ 2) = N3.frac (521614307051871147409) (327864680144207640270225) := hBridge9.trans hBridge8
  have hInt11 : (107495248486063583682300709818306619111021550625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (35243895261905357448087449703265584850489500817800646954047573517640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (272081485321203714220771377059526207413281 : Int) * (521614307051871147409 : Int) * (35243895261905357448087449703265584850489500817800646954047573517640625 : Int) = (141921595427463526631449534424004402097359436283700007335338929 : Int) * 107495248486063583682300709818306619111021550625 * 327864680144207640270225 := rfl
  have hBridge15 : (q11EdgeS003G004082F03LogP2 * (q11EdgeS003G004082F03LogY ^ 2)) = N3.frac (141921595427463526631449534424004402097359436283700007335338929) (35243895261905357448087449703265584850489500817800646954047573517640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (35243895261905357448087449703265584850489500817800646954047573517640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (35243895261905357448087449703265584850489500817800646954047573517640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (141921595427463526631449534424004402097359436283700007335338929 : Int) * 35243895261905357448087449703265584850489500817800646954047573517640625 = (141921595427463526631449534424004402097359436283700007335338929 : Int) * 35243895261905357448087449703265584850489500817800646954047573517640625 := rfl
  have hBridge19 : (q11EdgeS003G004082F03LogP2 * (q11EdgeS003G004082F03LogY ^ 2)) = q11EdgeS003G004082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F03LogY ^ 2) 2 q11EdgeS003G004082F03LogP2 q11EdgeS003G004082F03LogP3 q11EdgeS003G004082F03LogP2_exact hBridge19
theorem q11EdgeS003G004082F03LogP4_exact : (q11EdgeS003G004082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082F03LogP4 := by
  have hBridge1 : q11EdgeS003G004082F03LogP4 = N3.frac (74028334654592392208578014260920616380415441136289874811246678284882949881135184961) (11555228447080555179653143407070754783754649409561733841318409042344286718487958453179437890625) := rfl
  have hBridge2 : q11EdgeS003G004082F03LogP3 = N3.frac (141921595427463526631449534424004402097359436283700007335338929) (35243895261905357448087449703265584850489500817800646954047573517640625) := rfl
  have hBridge3 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hInt4 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22838877097 : Int) * (22838877097 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 572594690985 * 572594690985 := rfl
  have hBridge8 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F03LogY ^ 2) = (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) := pow_two q11EdgeS003G004082F03LogY
  have hBridge10 : (q11EdgeS003G004082F03LogY ^ 2) = N3.frac (521614307051871147409) (327864680144207640270225) := hBridge9.trans hBridge8
  have hInt11 : (35243895261905357448087449703265584850489500817800646954047573517640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11555228447080555179653143407070754783754649409561733841318409042344286718487958453179437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (141921595427463526631449534424004402097359436283700007335338929 : Int) * (521614307051871147409 : Int) * (11555228447080555179653143407070754783754649409561733841318409042344286718487958453179437890625 : Int) = (74028334654592392208578014260920616380415441136289874811246678284882949881135184961 : Int) * 35243895261905357448087449703265584850489500817800646954047573517640625 * 327864680144207640270225 := rfl
  have hBridge15 : (q11EdgeS003G004082F03LogP3 * (q11EdgeS003G004082F03LogY ^ 2)) = N3.frac (74028334654592392208578014260920616380415441136289874811246678284882949881135184961) (11555228447080555179653143407070754783754649409561733841318409042344286718487958453179437890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11555228447080555179653143407070754783754649409561733841318409042344286718487958453179437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11555228447080555179653143407070754783754649409561733841318409042344286718487958453179437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (74028334654592392208578014260920616380415441136289874811246678284882949881135184961 : Int) * 11555228447080555179653143407070754783754649409561733841318409042344286718487958453179437890625 = (74028334654592392208578014260920616380415441136289874811246678284882949881135184961 : Int) * 11555228447080555179653143407070754783754649409561733841318409042344286718487958453179437890625 := rfl
  have hBridge19 : (q11EdgeS003G004082F03LogP3 * (q11EdgeS003G004082F03LogY ^ 2)) = q11EdgeS003G004082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F03LogY ^ 2) 3 q11EdgeS003G004082F03LogP3 q11EdgeS003G004082F03LogP4 q11EdgeS003G004082F03LogP3_exact hBridge19
theorem q11EdgeS003G004082F03LogP5_exact : (q11EdgeS003G004082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082F03LogP5 := by
  have hBridge1 : q11EdgeS003G004082F03LogP5 = N3.frac (38614238483059229688660765439207317747287966180720804968625446455309500978740824666343959234368510916049) (3788551278795315385336183733613261607271190864737809847949422167040797798606701320728949122044106432744022978994140625) := rfl
  have hBridge2 : q11EdgeS003G004082F03LogP4 = N3.frac (74028334654592392208578014260920616380415441136289874811246678284882949881135184961) (11555228447080555179653143407070754783754649409561733841318409042344286718487958453179437890625) := rfl
  have hBridge3 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hInt4 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22838877097 : Int) * (22838877097 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 572594690985 * 572594690985 := rfl
  have hBridge8 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F03LogY ^ 2) = (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) := pow_two q11EdgeS003G004082F03LogY
  have hBridge10 : (q11EdgeS003G004082F03LogY ^ 2) = N3.frac (521614307051871147409) (327864680144207640270225) := hBridge9.trans hBridge8
  have hInt11 : (11555228447080555179653143407070754783754649409561733841318409042344286718487958453179437890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3788551278795315385336183733613261607271190864737809847949422167040797798606701320728949122044106432744022978994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74028334654592392208578014260920616380415441136289874811246678284882949881135184961 : Int) * (521614307051871147409 : Int) * (3788551278795315385336183733613261607271190864737809847949422167040797798606701320728949122044106432744022978994140625 : Int) = (38614238483059229688660765439207317747287966180720804968625446455309500978740824666343959234368510916049 : Int) * 11555228447080555179653143407070754783754649409561733841318409042344286718487958453179437890625 * 327864680144207640270225 := rfl
  have hBridge15 : (q11EdgeS003G004082F03LogP4 * (q11EdgeS003G004082F03LogY ^ 2)) = N3.frac (38614238483059229688660765439207317747287966180720804968625446455309500978740824666343959234368510916049) (3788551278795315385336183733613261607271190864737809847949422167040797798606701320728949122044106432744022978994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3788551278795315385336183733613261607271190864737809847949422167040797798606701320728949122044106432744022978994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3788551278795315385336183733613261607271190864737809847949422167040797798606701320728949122044106432744022978994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38614238483059229688660765439207317747287966180720804968625446455309500978740824666343959234368510916049 : Int) * 3788551278795315385336183733613261607271190864737809847949422167040797798606701320728949122044106432744022978994140625 = (38614238483059229688660765439207317747287966180720804968625446455309500978740824666343959234368510916049 : Int) * 3788551278795315385336183733613261607271190864737809847949422167040797798606701320728949122044106432744022978994140625 := rfl
  have hBridge19 : (q11EdgeS003G004082F03LogP4 * (q11EdgeS003G004082F03LogY ^ 2)) = q11EdgeS003G004082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F03LogY ^ 2) 4 q11EdgeS003G004082F03LogP4 q11EdgeS003G004082F03LogP5 q11EdgeS003G004082F03LogP4_exact hBridge19
theorem q11EdgeS003G004082F03LogP6_exact : (q11EdgeS003G004082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082F03LogP6 := by
  have hBridge1 : q11EdgeS003G004082F03LogP6 = N3.frac (20141739248676636190445656775120187415972309015777195347923694603752581976733512646930005611145532154639450121797203302867041) (1242132153232154904270140316329803023457482044589014202117042283347057393419662413719241541410972598421593456999763576585393202858066650390625) := rfl
  have hBridge2 : q11EdgeS003G004082F03LogP5 = N3.frac (38614238483059229688660765439207317747287966180720804968625446455309500978740824666343959234368510916049) (3788551278795315385336183733613261607271190864737809847949422167040797798606701320728949122044106432744022978994140625) := rfl
  have hBridge3 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hInt4 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (22838877097 : Int) * (22838877097 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 572594690985 * 572594690985 := rfl
  have hBridge8 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F03LogY ^ 2) = (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) := pow_two q11EdgeS003G004082F03LogY
  have hBridge10 : (q11EdgeS003G004082F03LogY ^ 2) = N3.frac (521614307051871147409) (327864680144207640270225) := hBridge9.trans hBridge8
  have hInt11 : (3788551278795315385336183733613261607271190864737809847949422167040797798606701320728949122044106432744022978994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1242132153232154904270140316329803023457482044589014202117042283347057393419662413719241541410972598421593456999763576585393202858066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38614238483059229688660765439207317747287966180720804968625446455309500978740824666343959234368510916049 : Int) * (521614307051871147409 : Int) * (1242132153232154904270140316329803023457482044589014202117042283347057393419662413719241541410972598421593456999763576585393202858066650390625 : Int) = (20141739248676636190445656775120187415972309015777195347923694603752581976733512646930005611145532154639450121797203302867041 : Int) * 3788551278795315385336183733613261607271190864737809847949422167040797798606701320728949122044106432744022978994140625 * 327864680144207640270225 := rfl
  have hBridge15 : (q11EdgeS003G004082F03LogP5 * (q11EdgeS003G004082F03LogY ^ 2)) = N3.frac (20141739248676636190445656775120187415972309015777195347923694603752581976733512646930005611145532154639450121797203302867041) (1242132153232154904270140316329803023457482044589014202117042283347057393419662413719241541410972598421593456999763576585393202858066650390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1242132153232154904270140316329803023457482044589014202117042283347057393419662413719241541410972598421593456999763576585393202858066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1242132153232154904270140316329803023457482044589014202117042283347057393419662413719241541410972598421593456999763576585393202858066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20141739248676636190445656775120187415972309015777195347923694603752581976733512646930005611145532154639450121797203302867041 : Int) * 1242132153232154904270140316329803023457482044589014202117042283347057393419662413719241541410972598421593456999763576585393202858066650390625 = (20141739248676636190445656775120187415972309015777195347923694603752581976733512646930005611145532154639450121797203302867041 : Int) * 1242132153232154904270140316329803023457482044589014202117042283347057393419662413719241541410972598421593456999763576585393202858066650390625 := rfl
  have hBridge19 : (q11EdgeS003G004082F03LogP5 * (q11EdgeS003G004082F03LogY ^ 2)) = q11EdgeS003G004082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F03LogY ^ 2) 5 q11EdgeS003G004082F03LogP5 q11EdgeS003G004082F03LogP6 q11EdgeS003G004082F03LogP5_exact hBridge19
def q11EdgeS003G004082F03LogPositive : QI := ⟨((1949187563727 : Rat) / 549755813888), ((121824222733 : Rat) / 34359738368)⟩
theorem q11EdgeS003G004082F03LogPositive_exact : logPos q11EdgeS003G004082F03LogArgument q11EdgeS003G004082F03LogK = q11EdgeS003G004082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082F03LogArgument q11EdgeS003G004082F03LogK q11EdgeS003G004082F03LogDown q11EdgeS003G004082F03LogUp q11EdgeS003G004082F03LogY q11EdgeS003G004082F03LogH0 q11EdgeS003G004082F03LogP6 q11EdgeS003G004082F03LogPositive
    q11EdgeS003G004082F03LogDown_exact q11EdgeS003G004082F03LogUp_exact q11EdgeS003G004082F03LogY_exact q11EdgeS003G004082F03LogH0_exact q11EdgeS003G004082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F03LogDown = N3.frac (297716784041) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G004082F03LogUp = N3.frac (1190867136165) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G004082F03LogY = N3.frac (22838877097) (572594690985) := rfl
  have hBridge7 : q11EdgeS003G004082F03LogH0 = N3.frac (97291099623139315625102312922956098117480676347213610437426965387078373945959838487679053686152569123554159909425520756) (97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375) := rfl
  have hBridge8 : q11EdgeS003G004082F03LogP6 = N3.frac (20141739248676636190445656775120187415972309015777195347923694603752581976733512646930005611145532154639450121797203302867041) (1242132153232154904270140316329803023457482044589014202117042283347057393419662413719241541410972598421593456999763576585393202858066650390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (297716784041 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 297716784040 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (572594690985 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 572594690984 rfl
  have hInt15 : (0 : Int) * 572594690985 ≤ (22838877097 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22838877097 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G004082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (55678811618240841700726167015711706579510907032045863181928756688914889796114191761519922602002892476202872763747486830636083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22838877097 : Int) * (97291099623139315625102312922956098117480676347213610437426965387078373945959838487679053686152569123554159909425520756 : Int) * (55678811618240841700726167015711706579510907032045863181928756688914889796114191761519922602002892476202872763747486830636083984375 : Int) = (2222019466924861846870403452897829154831814234366446547186030871389156014458383670918072255919303337003650465994454120421506525332 : Int) * 572594690985 * 97239482822413094890295382496073714586627232194937119430701835620713810164238667232043027465798731773763256460849609375 := rfl
  have hBridge21 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogH0) = N3.frac (2222019466924861846870403452897829154831814234366446547186030871389156014458383670918072255919303337003650465994454120421506525332) (55678811618240841700726167015711706579510907032045863181928756688914889796114191761519922602002892476202872763747486830636083984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (55678811618240841700726167015711706579510907032045863181928756688914889796114191761519922602002892476202872763747486830636083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (55678811618240841700726167015711706579510907032045863181928756688914889796114191761519922602002892476202872763747486830636083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (2222019466924861846870403452897829154831814234366446547186030871389156014458383670918072255919303337003650465994454120421506525332 : Int) * (55678811618240841700726167015711706579510907032045863181928756688914889796114191761519922602002892476202872763747486830636083984375 : Int) = (4444038933849723693740806905795658309663628468732893094372061742778312028916767341836144511838606674007300931988908240843013050664 : Int) * 1 * 55678811618240841700726167015711706579510907032045863181928756688914889796114191761519922602002892476202872763747486830636083984375 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogH0)) = N3.frac (4444038933849723693740806905795658309663628468732893094372061742778312028916767341836144511838606674007300931988908240843013050664) (55678811618240841700726167015711706579510907032045863181928756688914889796114191761519922602002892476202872763747486830636083984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1242132153232154904270140316329803023457482044589014202117042283347057393419662413719241541410972598421593456999763576585393202858066650390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (711238276442498406376213251391453711562555637607632578386984159035287139694191172206588334952790935881514804262077510352971602455234092494953951416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22838877097 : Int) * (20141739248676636190445656775120187415972309015777195347923694603752581976733512646930005611145532154639450121797203302867041 : Int) * (711238276442498406376213251391453711562555637607632578386984159035287139694191172206588334952790935881514804262077510352971602455234092494953951416015625 : Int) = (460014707220346813848970640744415327796997580366640398486589415189267334763034008864329552514473182260471999679388006992502817131059977 : Int) * 572594690985 * 1242132153232154904270140316329803023457482044589014202117042283347057393419662413719241541410972598421593456999763576585393202858066650390625 := rfl
  have hBridge31 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogP6) = N3.frac (460014707220346813848970640744415327796997580366640398486589415189267334763034008864329552514473182260471999679388006992502817131059977) (711238276442498406376213251391453711562555637607632578386984159035287139694191172206588334952790935881514804262077510352971602455234092494953951416015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (572594690985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (22838877097 : Int) * (22838877097 : Int) * (327864680144207640270225 : Int) = (521614307051871147409 : Int) * 572594690985 * 572594690985 := rfl
  have hBridge36 : (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) = N3.frac (521614307051871147409) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G004082F03LogY ^ 2) = (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogY) := pow_two q11EdgeS003G004082F03LogY
  have hBridge38 : (q11EdgeS003G004082F03LogY ^ 2) = N3.frac (521614307051871147409) (327864680144207640270225) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 327864680144207640270225 - (521614307051871147409 : Int) * 1) * (327864680144207640270225 : Int) = (327343065837155769122816 : Int) * 1 * 327864680144207640270225 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G004082F03LogY ^ 2)) = N3.frac (327343065837155769122816) (327864680144207640270225) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (711238276442498406376213251391453711562555637607632578386984159035287139694191172206588334952790935881514804262077510352971602455234092494953951416015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (327864680144207640270225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (710106736257833976413310834760111270476417671722379534419959179983353954220965395280610949775219660471768745625362621406067518645986737625497600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (327343065837155769122816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (460014707220346813848970640744415327796997580366640398486589415189267334763034008864329552514473182260471999679388006992502817131059977 : Int) * 327864680144207640270225 * (710106736257833976413310834760111270476417671722379534419959179983353954220965395280610949775219660471768745625362621406067518645986737625497600000000000 : Int) = (460014707220346813848970640744415327796997580366640398486589415189267334763034008864329552514473182260471999679388006992502817131059977 : Int) * 711238276442498406376213251391453711562555637607632578386984159035287139694191172206588334952790935881514804262077510352971602455234092494953951416015625 * (327343065837155769122816 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogP6) / ((1 : Rat) - (q11EdgeS003G004082F03LogY ^ 2))) = N3.frac (460014707220346813848970640744415327796997580366640398486589415189267334763034008864329552514473182260471999679388006992502817131059977) (710106736257833976413310834760111270476417671722379534419959179983353954220965395280610949775219660471768745625362621406067518645986737625497600000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (710106736257833976413310834760111270476417671722379534419959179983353954220965395280610949775219660471768745625362621406067518645986737625497600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (355053368128916988206655417380055635238208835861189767209979589991676977110482697640305474887609830235884372812681310703033759322993368812748800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (460014707220346813848970640744415327796997580366640398486589415189267334763034008864329552514473182260471999679388006992502817131059977 : Int) * (355053368128916988206655417380055635238208835861189767209979589991676977110482697640305474887609830235884372812681310703033759322993368812748800000000000 : Int) = (460014707220346813848970640744415327796997580366640398486589415189267334763034008864329552514473182260471999679388006992502817131059977 : Int) * 1 * 710106736257833976413310834760111270476417671722379534419959179983353954220965395280610949775219660471768745625362621406067518645986737625497600000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogP6) / ((1 : Rat) - (q11EdgeS003G004082F03LogY ^ 2)))) = N3.frac (460014707220346813848970640744415327796997580366640398486589415189267334763034008864329552514473182260471999679388006992502817131059977) (355053368128916988206655417380055635238208835861189767209979589991676977110482697640305474887609830235884372812681310703033759322993368812748800000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G004082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G004082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G004082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G004082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1190867136165 : Int) * 274877906944 - (297716784041 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G004082F03LogUp - q11EdgeS003G004082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1190867136164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (297716784041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1190867136164 : Int) = (1 : Int) * 1099511627776 * (297716784041 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G004082F03LogUp - q11EdgeS003G004082F03LogDown) / q11EdgeS003G004082F03LogDown) = N3.frac (1) (1190867136164) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (55678811618240841700726167015711706579510907032045863181928756688914889796114191761519922602002892476202872763747486830636083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (355053368128916988206655417380055635238208835861189767209979589991676977110482697640305474887609830235884372812681310703033759322993368812748800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (27339109345926608091912467138264283913342080361311612075168428429359127237507167718303521566345956928163096706576460924133599467870489398581657600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((4444038933849723693740806905795658309663628468732893094372061742778312028916767341836144511838606674007300931988908240843013050664 : Int) * 355053368128916988206655417380055635238208835861189767209979589991676977110482697640305474887609830235884372812681310703033759322993368812748800000000000 - (460014707220346813848970640744415327796997580366640398486589415189267334763034008864329552514473182260471999679388006992502817131059977 : Int) * 55678811618240841700726167015711706579510907032045863181928756688914889796114191761519922602002892476202872763747486830636083984375) * (27339109345926608091912467138264283913342080361311612075168428429359127237507167718303521566345956928163096706576460924133599467870489398581657600000000000 : Int) = (2182087993959080417065280098663960951404796300689284486922852375688728607144775614915476288467196451432622483217100581198328912090933859136831638077906507 : Int) * 55678811618240841700726167015711706579510907032045863181928756688914889796114191761519922602002892476202872763747486830636083984375 * 355053368128916988206655417380055635238208835861189767209979589991676977110482697640305474887609830235884372812681310703033759322993368812748800000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogP6) / ((1 : Rat) - (q11EdgeS003G004082F03LogY ^ 2))))) = N3.frac (2182087993959080417065280098663960951404796300689284486922852375688728607144775614915476288467196451432622483217100581198328912090933859136831638077906507) (27339109345926608091912467138264283913342080361311612075168428429359127237507167718303521566345956928163096706576460924133599467870489398581657600000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G004082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (27339109345926608091912467138264283913342080361311612075168428429359127237507167718303521566345956928163096706576460924133599467870489398581657600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (53396697941262906429516537379422429518246250705686742334313336776092045385756186949811565559269447125318548255032150242448436460684549606604800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((2182087993959080417065280098663960951404796300689284486922852375688728607144775614915476288467196451432622483217100581198328912090933859136831638077906507 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 27339109345926608091912467138264283913342080361311612075168428429359127237507167718303521566345956928163096706576460924133599467870489398581657600000000000) * (53396697941262906429516537379422429518246250705686742334313336776092045385756186949811565559269447125318548255032150242448436460684549606604800000000000000000000 : Int) = (189320743759188427843529633594361065103013922012603991318580316849268682545267133639953506750547866379224188526185756708866350271044093948797129190948962960671383 : Int) * 27339109345926608091912467138264283913342080361311612075168428429359127237507167718303521566345956928163096706576460924133599467870489398581657600000000000 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogP6) / ((1 : Rat) - (q11EdgeS003G004082F03LogY ^ 2))))) + ((q11EdgeS003G004082F03LogK : Rat) * L2.lo)) = N3.frac (189320743759188427843529633594361065103013922012603991318580316849268682545267133639953506750547866379224188526185756708866350271044093948797129190948962960671383) (53396697941262906429516537379422429518246250705686742334313336776092045385756186949811565559269447125318548255032150242448436460684549606604800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (55678811618240841700726167015711706579510907032045863181928756688914889796114191761519922602002892476202872763747486830636083984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (355053368128916988206655417380055635238208835861189767209979589991676977110482697640305474887609830235884372812681310703033759322993368812748800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5467821869185321618382493427652856782668416072262322415033685685871825447501433543660704313269191385632619341315292184826719893574097879716331520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((4444038933849723693740806905795658309663628468732893094372061742778312028916767341836144511838606674007300931988908240843013050664 : Int) * 355053368128916988206655417380055635238208835861189767209979589991676977110482697640305474887609830235884372812681310703033759322993368812748800000000000 + (460014707220346813848970640744415327796997580366640398486589415189267334763034008864329552514473182260471999679388006992502817131059977 : Int) * 55678811618240841700726167015711706579510907032045863181928756688914889796114191761519922602002892476202872763747486830636083984375) * (5467821869185321618382493427652856782668416072262322415033685685871825447501433543660704313269191385632619341315292184826719893574097879716331520000000000 : Int) = (436417598791816097581509002119474056829254995065848993532095950430269994815909110812529168394886763307874714089194129862203372543337387196453095252228593 : Int) * 55678811618240841700726167015711706579510907032045863181928756688914889796114191761519922602002892476202872763747486830636083984375 * 355053368128916988206655417380055635238208835861189767209979589991676977110482697640305474887609830235884372812681310703033759322993368812748800000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogP6) / ((1 : Rat) - (q11EdgeS003G004082F03LogY ^ 2))))) = N3.frac (436417598791816097581509002119474056829254995065848993532095950430269994815909110812529168394886763307874714089194129862203372543337387196453095252228593) (5467821869185321618382493427652856782668416072262322415033685685871825447501433543660704313269191385632619341315292184826719893574097879716331520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5467821869185321618382493427652856782668416072262322415033685685871825447501433543660704313269191385632619341315292184826719893574097879716331520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1190867136164 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5467821869185321618382493427652856782668416072262322415033685685871825447501433543660704313269191385632619341315292184826719893574097879716331520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((436417598791816097581509002119474056829254995065848993532095950430269994815909110812529168394886763307874714089194129862203372543337387196453095252228593 : Int) * 1190867136164 + (1 : Int) * 5467821869185321618382493427652856782668416072262322415033685685871825447501433543660704313269191385632619341315292184826719893574097879716331520000000000) * (5467821869185321618382493427652856782668416072262322415033685685871825447501433543660704313269191385632619341315292184826719893574097879716331520000000000 : Int) = (436417598796407560141134395760871789439506176465977263024152271831968705372981060202642855975633016725373344117021889160409028677861022490988775252228593 : Int) * 5467821869185321618382493427652856782668416072262322415033685685871825447501433543660704313269191385632619341315292184826719893574097879716331520000000000 * 1190867136164 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogP6) / ((1 : Rat) - (q11EdgeS003G004082F03LogY ^ 2))))) + ((q11EdgeS003G004082F03LogUp - q11EdgeS003G004082F03LogDown) / q11EdgeS003G004082F03LogDown)) = N3.frac (436417598796407560141134395760871789439506176465977263024152271831968705372981060202642855975633016725373344117021889160409028677861022490988775252228593) (5467821869185321618382493427652856782668416072262322415033685685871825447501433543660704313269191385632619341315292184826719893574097879716331520000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G004082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5467821869185321618382493427652856782668416072262322415033685685871825447501433543660704313269191385632619341315292184826719893574097879716331520000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (53396697941262906429516537379422429518246250705686742334313336776092045385756186949811565559269447125318548255032150242448436460684549606604800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((436417598796407560141134395760871789439506176465977263024152271831968705372981060202642855975633016725373344117021889160409028677861022490988775252228593 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 5467821869185321618382493427652856782668416072262322415033685685871825447501433543660704313269191385632619341315292184826719893574097879716331520000000000) * (53396697941262906429516537379422429518246250705686742334313336776092045385756186949811565559269447125318548255032150242448436460684549606604800000000000000000000 : Int) = (189320743759233266483719257474966594470694189429267903911870589086139137584517078616993611491951195423727629630091496258172076276573886054146309338454019415735657 : Int) * 5467821869185321618382493427652856782668416072262322415033685685871825447501433543660704313269191385632619341315292184826719893574097879716331520000000000 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogP6) / ((1 : Rat) - (q11EdgeS003G004082F03LogY ^ 2))))) + ((q11EdgeS003G004082F03LogUp - q11EdgeS003G004082F03LogDown) / q11EdgeS003G004082F03LogDown)) + ((q11EdgeS003G004082F03LogK : Rat) * L2.hi)) = N3.frac (189320743759233266483719257474966594470694189429267903911870589086139137584517078616993611491951195423727629630091496258172076276573886054146309338454019415735657) (53396697941262906429516537379422429518246250705686742334313336776092045385756186949811565559269447125318548255032150242448436460684549606604800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (53396697941262906429516537379422429518246250705686742334313336776092045385756186949811565559269447125318548255032150242448436460684549606604800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3898375127454 : Int) * 53396697941262906429516537379422429518246250705686742334313336776092045385756186949811565559269447125318548255032150242448436460684549606604800000000000000000000 ≤ (189320743759188427843529633594361065103013922012603991318580316849268682545267133639953506750547866379224188526185756708866350271044093948797129190948962960671383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34739397052581388522119555992387102328940893040005040263395889792837016578294727853981214132721370397995761239352829703718803976430353727880991026924592151134208 rfl
  have hInt114 : (189320743759188427843529633594361065103013922012603991318580316849268682545267133639953506750547866379224188526185756708866350271044093948797129190948962960671383 : Int) * 1099511627776 < ((3898375127454 : Int)+1) * 53396697941262906429516537379422429518246250705686742334313336776092045385756186949811565559269447125318548255032150242448436460684549606604800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18657300888681517907396981387035327189305357665681702070917446983255028807461459095830351426548076727322787015679320538729632484254195878723808973075407848865791 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogP6) / ((1 : Rat) - (q11EdgeS003G004082F03LogY ^ 2))))) + ((q11EdgeS003G004082F03LogK : Rat) * L2.lo))) = N3.frac (3898375127454) 1099511627776 := root129_rdn_cert (3898375127454 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (53396697941262906429516537379422429518246250705686742334313336776092045385756186949811565559269447125318548255032150242448436460684549606604800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3898375127456 : Int)-1) * 53396697941262906429516537379422429518246250705686742334313336776092045385756186949811565559269447125318548255032150242448436460684549606604800000000000000000000 < (189320743759233266483719257474966594470694189429267903911870589086139137584517078616993611491951195423727629630091496258172076276573886054146309338454019415735657 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30643305373474208362390490217267505221807605299890980756697217264273943016339051558079508840769197061423256110560090478786462531096944971624599125420696594808831 rfl
  have hInt118 : (189320743759233266483719257474966594470694189429267903911870589086139137584517078616993611491951195423727629630091496258172076276573886054146309338454019415735657 : Int) * 1099511627776 ≤ (3898375127456 : Int) * 53396697941262906429516537379422429518246250705686742334313336776092045385756186949811565559269447125318548255032150242448436460684549606604800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 22753392567788698067126047162154924296438645405795761577616119511818102369417135391732056718500250063895292144472059763661973929587604634980200874579303405191168 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogP6) / ((1 : Rat) - (q11EdgeS003G004082F03LogY ^ 2))))) + ((q11EdgeS003G004082F03LogUp - q11EdgeS003G004082F03LogDown) / q11EdgeS003G004082F03LogDown)) + ((q11EdgeS003G004082F03LogK : Rat) * L2.hi))) = N3.frac (3898375127456) 1099511627776 := root129_rup_cert (3898375127456 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G004082F03LogPositive.lo = N3.frac (1949187563727) (549755813888) := rfl
  have hBridge121 : q11EdgeS003G004082F03LogPositive.hi = N3.frac (121824222733) (34359738368) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3898375127454 : Int) * 549755813888 = (1949187563727 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogP6) / ((1 : Rat) - (q11EdgeS003G004082F03LogY ^ 2))))) + ((q11EdgeS003G004082F03LogK : Rat) * L2.lo))) = q11EdgeS003G004082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3898375127456 : Int) * 34359738368 = (121824222733 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G004082F03LogY * q11EdgeS003G004082F03LogP6) / ((1 : Rat) - (q11EdgeS003G004082F03LogY ^ 2))))) + ((q11EdgeS003G004082F03LogUp - q11EdgeS003G004082F03LogDown) / q11EdgeS003G004082F03LogDown)) + ((q11EdgeS003G004082F03LogK : Rat) * L2.hi))) = q11EdgeS003G004082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G004082F03LogValue : QI := ⟨((1949187563727 : Rat) / 549755813888), ((121824222733 : Rat) / 34359738368)⟩
theorem q11EdgeS003G004082F03LogValue_exact : logI q11EdgeS003G004082F03LogArgument = q11EdgeS003G004082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082F03LogArgument q11EdgeS003G004082F03LogK q11EdgeS003G004082F03LogPositive q11EdgeS003G004082F03LogValue q11EdgeS003G004082F03LogK_exact q11EdgeS003G004082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F03LogArgument = N3.frac (55152562317655730143126486155235311795215481) (1591300619533030512853638941169162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt7 : (0 : Int) * 1591300619533030512853638941169162025000000 < (55152562317655730143126486155235311795215481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 55152562317655730143126486155235311795215480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082F03LogPositive.lo = N3.frac (1949187563727) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G004082F03LogPositive.hi = N3.frac (121824222733) (34359738368) := rfl
  have hBridge11 : q11EdgeS003G004082F03LogValue.lo = N3.frac (1949187563727) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G004082F03LogValue.hi = N3.frac (121824222733) (34359738368) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1949187563727 : Int) * 549755813888 = (1949187563727 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G004082F03LogPositive.lo = q11EdgeS003G004082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (121824222733 : Int) * 34359738368 = (121824222733 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS003G004082F03LogPositive.hi = q11EdgeS003G004082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082F03AtanMagnitude : Rat := ((2473804772473911188647 : Rat) / 91391615725000000000)
def q11EdgeS003G004082F03AtanReduced : Rat := ((91391615725000000000 : Rat) / 2473804772473911188647)
def q11EdgeS003G004082F03AtanRatio : Rat := ((91391615725000000000 : Rat) / 2473804772473911188647)
def q11EdgeS003G004082F03AtanDown : Rat := ((10155019637 : Rat) / 274877906944)
def q11EdgeS003G004082F03AtanUp : Rat := ((40620078549 : Rat) / 1099511627776)
def q11EdgeS003G004082F03AtanIndex : Nat := 0
theorem q11EdgeS003G004082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082F03AtanArgument = q11EdgeS003G004082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082F03AtanArgument = N3.frac (2473804772473911188647) (91391615725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt5 : (0 : Int) * 91391615725000000000 ≤ (2473804772473911188647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2473804772473911188647 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082F03AtanMagnitude = N3.frac (2473804772473911188647) (91391615725000000000) := rfl
  have hInt8 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2473804772473911188647 : Int) * 91391615725000000000 = (2473804772473911188647 : Int) * 91391615725000000000 := rfl
  have hBridge11 : q11EdgeS003G004082F03AtanArgument = q11EdgeS003G004082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082F03AtanMagnitude = q11EdgeS003G004082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G004082F03AtanMagnitude = N3.frac (2473804772473911188647) (91391615725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt5 : (1 : Int) * 91391615725000000000 < (2473804772473911188647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382413156748911188646 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2473804772473911188647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2473804772473911188647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 91391615725000000000 * (2473804772473911188647 : Int) = (91391615725000000000 : Int) * 1 * (2473804772473911188647 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082F03AtanMagnitude) = N3.frac (91391615725000000000) (2473804772473911188647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082F03AtanReduced = N3.frac (91391615725000000000) (2473804772473911188647) := rfl
  have hInt14 : (2473804772473911188647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2473804772473911188647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (91391615725000000000 : Int) * 2473804772473911188647 = (91391615725000000000 : Int) * 2473804772473911188647 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082F03AtanMagnitude) = q11EdgeS003G004082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082F03AtanIndex_exact : atIdx q11EdgeS003G004082F03AtanReduced = q11EdgeS003G004082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G004082F03AtanReduced = N3.frac (91391615725000000000) (2473804772473911188647) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2473804772473911188647 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2473804772473911188646 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (91391615725000000000 : Int) * 8 < (1 : Int) * 2473804772473911188647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1742671846673911188646 rfl
  have hBridge13 : q11EdgeS003G004082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G004082F03AtanIndex]
theorem q11EdgeS003G004082F03AtanRatio_exact : (q11EdgeS003G004082F03AtanReduced - (q11EdgeS003G004082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082F03AtanReduced * ((q11EdgeS003G004082F03AtanIndex : Rat) / 4)) = q11EdgeS003G004082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G004082F03AtanReduced = N3.frac (91391615725000000000) (2473804772473911188647) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G004082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G004082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G004082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2473804772473911188647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2473804772473911188647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((91391615725000000000 : Int) * 1 - (0 : Int) * 2473804772473911188647) * (2473804772473911188647 : Int) = (91391615725000000000 : Int) * 2473804772473911188647 * 1 := rfl
  have hBridge16 : (q11EdgeS003G004082F03AtanReduced - ((q11EdgeS003G004082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (91391615725000000000) (2473804772473911188647) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2473804772473911188647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91391615725000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2473804772473911188647 * 1 := rfl
  have hBridge22 : (q11EdgeS003G004082F03AtanReduced * ((q11EdgeS003G004082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082F03AtanReduced * ((q11EdgeS003G004082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2473804772473911188647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2473804772473911188647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (91391615725000000000 : Int) * 1 * (2473804772473911188647 : Int) = (91391615725000000000 : Int) * 2473804772473911188647 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082F03AtanReduced - ((q11EdgeS003G004082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082F03AtanReduced * ((q11EdgeS003G004082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (91391615725000000000) (2473804772473911188647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082F03AtanRatio = N3.frac (91391615725000000000) (2473804772473911188647) := rfl
  have hInt35 : (2473804772473911188647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2473804772473911188647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (91391615725000000000 : Int) * 2473804772473911188647 = (91391615725000000000 : Int) * 2473804772473911188647 := rfl
  have hBridge38 : ((q11EdgeS003G004082F03AtanReduced - ((q11EdgeS003G004082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082F03AtanReduced * ((q11EdgeS003G004082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082F03AtanDown_exact : rdn q11EdgeS003G004082F03AtanRatio = q11EdgeS003G004082F03AtanDown := by
  have hBridge1 : q11EdgeS003G004082F03AtanRatio = N3.frac (91391615725000000000) (2473804772473911188647) := rfl
  have hInt2 : 0 < (2473804772473911188647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (40620078548 : Int) * 2473804772473911188647 ≤ (91391615725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 565887613982814155444 rfl
  have hInt4 : (91391615725000000000 : Int) * 1099511627776 < ((40620078548 : Int)+1) * 2473804772473911188647 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1907917158491097033202 rfl
  have hBridge5 : (rdn q11EdgeS003G004082F03AtanRatio) = N3.frac (40620078548) 1099511627776 := root129_rdn_cert (40620078548 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40620078548 : Int) * 274877906944 = (10155019637 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082F03AtanRatio) = q11EdgeS003G004082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082F03AtanUp_exact : rup q11EdgeS003G004082F03AtanRatio = q11EdgeS003G004082F03AtanUp := by
  have hBridge1 : q11EdgeS003G004082F03AtanRatio = N3.frac (91391615725000000000) (2473804772473911188647) := rfl
  have hInt2 : 0 < (2473804772473911188647 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((40620078549 : Int)-1) * 2473804772473911188647 < (91391615725000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 565887613982814155443 rfl
  have hInt4 : (91391615725000000000 : Int) * 1099511627776 ≤ (40620078549 : Int) * 2473804772473911188647 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1907917158491097033203 rfl
  have hBridge5 : (rup q11EdgeS003G004082F03AtanRatio) = N3.frac (40620078549) 1099511627776 := root129_rup_cert (40620078549 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082F03AtanUp = N3.frac (40620078549) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40620078549 : Int) * 1099511627776 = (40620078549 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082F03AtanRatio) = q11EdgeS003G004082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082F03AtanH0 : Rat := ((1218445440460512632593707350707393883923562430369594879628170504295088212241317695009107939592035274705133422293455579 : Rat) / (495 * 2 ^ 380))
def q11EdgeS003G004082F03AtanH1 : Rat := ((5373375383571252279826945578949771785679422422303423300116273450597426548514439956318192638989 : Rat) / (495 * 2 ^ 304))
def q11EdgeS003G004082F03AtanH2 : Rat := ((42662967592771023653209302345600548988626174674131514951001822037983179 : Rat) / (495 * 2 ^ 228))
def q11EdgeS003G004082F03AtanH3 : Rat := ((564590782984803183951161767508908438903131460879 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G004082F03AtanH4 : Rat := ((830208381170606857104575 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G004082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082F03AtanP1 : Rat := ((103124423827855611769 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G004082F03AtanP2 : Rat := ((10634646789827194267325182511425251309361 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G004082F03AtanP3 : Rat := ((1096691822813683702666441075829718644163378878528618931469609 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G004082F03AtanP4 : Rat := ((113095712344381848239462169983830654808693012013670158965122934247055244926228321 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G004082F03AtanP5 : Rat := ((11662930172915275522677182294329325946355037822788218375488755759345838247529254344526662955228709849 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G004082F03AtanP6 : Rat := ((1202732954226400209480012211399637891165931379495365983629749613236277680261656591552005033485957193745475176356490612881 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G004082F03AtanH6_exact : hsum (-q11EdgeS003G004082F03AtanDown ^ 2) 6 0 = q11EdgeS003G004082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10155019637 : Int) * (10155019637 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (103124423827855611769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03AtanDown ^ 2) = (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) := pow_two q11EdgeS003G004082F03AtanDown
  have hBridge8 : (q11EdgeS003G004082F03AtanDown ^ 2) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F03AtanDown ^ 2)) = N3.frac (-103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082F03AtanH5_exact : hsum (-q11EdgeS003G004082F03AtanDown ^ 2) 5 1 = q11EdgeS003G004082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10155019637 : Int) * (10155019637 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (103124423827855611769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03AtanDown ^ 2) = (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) := pow_two q11EdgeS003G004082F03AtanDown
  have hBridge8 : (q11EdgeS003G004082F03AtanDown ^ 2) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F03AtanDown ^ 2)) = N3.frac (-103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-103124423827855611769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH6)) = q11EdgeS003G004082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F03AtanDown ^ 2) 5 0 q11EdgeS003G004082F03AtanH6 q11EdgeS003G004082F03AtanH5 q11EdgeS003G004082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_820ec1ae86127ea5 : q11EdgeS003G004082F03AtanH4 = N3.frac (830208381170606857104575) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F03AtanH4_exact : hsum (-q11EdgeS003G004082F03AtanDown ^ 2) 4 2 = q11EdgeS003G004082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10155019637 : Int) * (10155019637 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (103124423827855611769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03AtanDown ^ 2) = (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) := pow_two q11EdgeS003G004082F03AtanDown
  have hBridge8 : (q11EdgeS003G004082F03AtanDown ^ 2) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F03AtanDown ^ 2)) = N3.frac (-103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F03AtanH4 = N3.frac (830208381170606857104575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_820ec1ae86127ea5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-103124423827855611769 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-103124423827855611769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH5) = N3.frac (-103124423827855611769) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-103124423827855611769 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830208381170606857104575 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH5)) = N3.frac (830208381170606857104575) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830208381170606857104575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830208381170606857104575 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH5)) = q11EdgeS003G004082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F03AtanDown ^ 2) 4 1 q11EdgeS003G004082F03AtanH5 q11EdgeS003G004082F03AtanH4 q11EdgeS003G004082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_acd47319225274ca : q11EdgeS003G004082F03AtanH3 = N3.frac (564590782984803183951161767508908438903131460879) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F03AtanH3_exact : hsum (-q11EdgeS003G004082F03AtanDown ^ 2) 3 3 = q11EdgeS003G004082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10155019637 : Int) * (10155019637 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (103124423827855611769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03AtanDown ^ 2) = (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) := pow_two q11EdgeS003G004082F03AtanDown
  have hBridge8 : (q11EdgeS003G004082F03AtanDown ^ 2) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F03AtanDown ^ 2)) = N3.frac (-103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F03AtanH3 = N3.frac (564590782984803183951161767508908438903131460879) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_acd47319225274ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F03AtanH4 = N3.frac (830208381170606857104575) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_820ec1ae86127ea5
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-103124423827855611769 : Int) * (830208381170606857104575 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-85614760965275563988496627584519300633743175 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH4) = N3.frac (-85614760965275563988496627584519300633743175) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-85614760965275563988496627584519300633743175 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (564590782984803183951161767508908438903131460879 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH4)) = N3.frac (564590782984803183951161767508908438903131460879) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (564590782984803183951161767508908438903131460879 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (564590782984803183951161767508908438903131460879 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH4)) = q11EdgeS003G004082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F03AtanDown ^ 2) 3 2 q11EdgeS003G004082F03AtanH4 q11EdgeS003G004082F03AtanH3 q11EdgeS003G004082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f31d9b2d22a5d31f : q11EdgeS003G004082F03AtanH2 = N3.frac (42662967592771023653209302345600548988626174674131514951001822037983179) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F03AtanH2_exact : hsum (-q11EdgeS003G004082F03AtanDown ^ 2) 2 4 = q11EdgeS003G004082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10155019637 : Int) * (10155019637 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (103124423827855611769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03AtanDown ^ 2) = (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) := pow_two q11EdgeS003G004082F03AtanDown
  have hBridge8 : (q11EdgeS003G004082F03AtanDown ^ 2) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F03AtanDown ^ 2)) = N3.frac (-103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F03AtanH2 = N3.frac (42662967592771023653209302345600548988626174674131514951001822037983179) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f31d9b2d22a5d31f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F03AtanH3 = N3.frac (564590782984803183951161767508908438903131460879) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_acd47319225274ca
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-103124423827855611769 : Int) * (564590782984803183951161767508908438903131460879 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-8317585599117956308649910447709199683012418234550371813259319354993 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH3) = N3.frac (-8317585599117956308649910447709199683012418234550371813259319354993) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-8317585599117956308649910447709199683012418234550371813259319354993 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42662967592771023653209302345600548988626174674131514951001822037983179 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH3)) = N3.frac (42662967592771023653209302345600548988626174674131514951001822037983179) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42662967592771023653209302345600548988626174674131514951001822037983179 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42662967592771023653209302345600548988626174674131514951001822037983179 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH3)) = q11EdgeS003G004082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F03AtanDown ^ 2) 2 3 q11EdgeS003G004082F03AtanH3 q11EdgeS003G004082F03AtanH2 q11EdgeS003G004082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_cc2750d4a08945ad : q11EdgeS003G004082F03AtanH1 = N3.frac (5373375383571252279826945578949771785679422422303423300116273450597426548514439956318192638989) (((495 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F03AtanH1_exact : hsum (-q11EdgeS003G004082F03AtanDown ^ 2) 1 5 = q11EdgeS003G004082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10155019637 : Int) * (10155019637 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (103124423827855611769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03AtanDown ^ 2) = (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) := pow_two q11EdgeS003G004082F03AtanDown
  have hBridge8 : (q11EdgeS003G004082F03AtanDown ^ 2) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F03AtanDown ^ 2)) = N3.frac (-103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F03AtanH1 = N3.frac (5373375383571252279826945578949771785679422422303423300116273450597426548514439956318192638989) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cc2750d4a08945ad
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F03AtanH2 = N3.frac (42662967592771023653209302345600548988626174674131514951001822037983179) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_f31d9b2d22a5d31f
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-103124423827855611769 : Int) * (42662967592771023653209302345600548988626174674131514951001822037983179 : Int) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (-4399593951790987921751038450986559496454136974648401563137335698140082860768948005976433651 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH2) = N3.frac (-4399593951790987921751038450986559496454136974648401563137335698140082860768948005976433651) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 304 : Nat) : Int) + (-4399593951790987921751038450986559496454136974648401563137335698140082860768948005976433651 : Int) * 3) * (((495 * 2 ^ 304 : Nat) : Int) : Int) = (5373375383571252279826945578949771785679422422303423300116273450597426548514439956318192638989 : Int) * 3 * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH2)) = N3.frac (5373375383571252279826945578949771785679422422303423300116273450597426548514439956318192638989) (((495 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (5373375383571252279826945578949771785679422422303423300116273450597426548514439956318192638989 : Int) * ((495 * 2 ^ 304 : Nat) : Int) = (5373375383571252279826945578949771785679422422303423300116273450597426548514439956318192638989 : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH2)) = q11EdgeS003G004082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F03AtanDown ^ 2) 1 4 q11EdgeS003G004082F03AtanH2 q11EdgeS003G004082F03AtanH1 q11EdgeS003G004082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b34295bcfe14d05d : q11EdgeS003G004082F03AtanH0 = N3.frac (1218445440460512632593707350707393883923562430369594879628170504295088212241317695009107939592035274705133422293455579) (((495 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F03AtanH0_exact : hsum (-q11EdgeS003G004082F03AtanDown ^ 2) 0 6 = q11EdgeS003G004082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (10155019637 : Int) * (10155019637 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (103124423827855611769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082F03AtanDown ^ 2) = (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) := pow_two q11EdgeS003G004082F03AtanDown
  have hBridge8 : (q11EdgeS003G004082F03AtanDown ^ 2) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082F03AtanDown ^ 2)) = N3.frac (-103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082F03AtanH0 = N3.frac (1218445440460512632593707350707393883923562430369594879628170504295088212241317695009107939592035274705133422293455579) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b34295bcfe14d05d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082F03AtanH1 = N3.frac (5373375383571252279826945578949771785679422422303423300116273450597426548514439956318192638989) (((495 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_cc2750d4a08945ad
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-103124423827855611769 : Int) * (5373375383571252279826945578949771785679422422303423300116273450597426548514439956318192638989 : Int) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (-554126240441568036175452390799168171092003310429876661479822898763805064377258281520922668466802932321631156661541 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH1) = N3.frac (-554126240441568036175452390799168171092003310429876661479822898763805064377258281520922668466802932321631156661541) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 380 : Nat) : Int) + (-554126240441568036175452390799168171092003310429876661479822898763805064377258281520922668466802932321631156661541 : Int) * 1) * (((495 * 2 ^ 380 : Nat) : Int) : Int) = (1218445440460512632593707350707393883923562430369594879628170504295088212241317695009107939592035274705133422293455579 : Int) * 1 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH1)) = N3.frac (1218445440460512632593707350707393883923562430369594879628170504295088212241317695009107939592035274705133422293455579) (((495 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1218445440460512632593707350707393883923562430369594879628170504295088212241317695009107939592035274705133422293455579 : Int) * ((495 * 2 ^ 380 : Nat) : Int) = (1218445440460512632593707350707393883923562430369594879628170504295088212241317695009107939592035274705133422293455579 : Int) * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082F03AtanDown ^ 2)) * q11EdgeS003G004082F03AtanH1)) = q11EdgeS003G004082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082F03AtanDown ^ 2) 0 5 q11EdgeS003G004082F03AtanH1 q11EdgeS003G004082F03AtanH0 q11EdgeS003G004082F03AtanH1_exact hBridge33
theorem q11EdgeS003G004082F03AtanP0_exact : (q11EdgeS003G004082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G004082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_11cf4bc323e40227 : q11EdgeS003G004082F03AtanP1 = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F03AtanP1_exact : (q11EdgeS003G004082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G004082F03AtanP1 = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_11cf4bc323e40227
  have hBridge2 : q11EdgeS003G004082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10155019637 : Int) * (10155019637 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (103124423827855611769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F03AtanDown ^ 2) = (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) := pow_two q11EdgeS003G004082F03AtanDown
  have hBridge10 : (q11EdgeS003G004082F03AtanDown ^ 2) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (103124423827855611769 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (103124423827855611769 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F03AtanP0 * (q11EdgeS003G004082F03AtanDown ^ 2)) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103124423827855611769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (103124423827855611769 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F03AtanP0 * (q11EdgeS003G004082F03AtanDown ^ 2)) = q11EdgeS003G004082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F03AtanDown ^ 2) 0 q11EdgeS003G004082F03AtanP0 q11EdgeS003G004082F03AtanP1 q11EdgeS003G004082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_de1ff73e1de34283 : q11EdgeS003G004082F03AtanP2 = N3.frac (10634646789827194267325182511425251309361) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F03AtanP2_exact : (q11EdgeS003G004082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G004082F03AtanP2 = N3.frac (10634646789827194267325182511425251309361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_de1ff73e1de34283
  have hBridge2 : q11EdgeS003G004082F03AtanP1 = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_11cf4bc323e40227
  have hBridge3 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10155019637 : Int) * (10155019637 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (103124423827855611769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F03AtanDown ^ 2) = (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) := pow_two q11EdgeS003G004082F03AtanDown
  have hBridge10 : (q11EdgeS003G004082F03AtanDown ^ 2) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (103124423827855611769 : Int) * (103124423827855611769 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (10634646789827194267325182511425251309361 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F03AtanP1 * (q11EdgeS003G004082F03AtanDown ^ 2)) = N3.frac (10634646789827194267325182511425251309361) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10634646789827194267325182511425251309361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (10634646789827194267325182511425251309361 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F03AtanP1 * (q11EdgeS003G004082F03AtanDown ^ 2)) = q11EdgeS003G004082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F03AtanDown ^ 2) 1 q11EdgeS003G004082F03AtanP1 q11EdgeS003G004082F03AtanP2 q11EdgeS003G004082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_d756dc411aa9f0d6 : q11EdgeS003G004082F03AtanP3 = N3.frac (1096691822813683702666441075829718644163378878528618931469609) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F03AtanP3_exact : (q11EdgeS003G004082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G004082F03AtanP3 = N3.frac (1096691822813683702666441075829718644163378878528618931469609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d756dc411aa9f0d6
  have hBridge2 : q11EdgeS003G004082F03AtanP2 = N3.frac (10634646789827194267325182511425251309361) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_de1ff73e1de34283
  have hBridge3 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10155019637 : Int) * (10155019637 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (103124423827855611769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F03AtanDown ^ 2) = (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) := pow_two q11EdgeS003G004082F03AtanDown
  have hBridge10 : (q11EdgeS003G004082F03AtanDown ^ 2) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10634646789827194267325182511425251309361 : Int) * (103124423827855611769 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1096691822813683702666441075829718644163378878528618931469609 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F03AtanP2 * (q11EdgeS003G004082F03AtanDown ^ 2)) = N3.frac (1096691822813683702666441075829718644163378878528618931469609) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1096691822813683702666441075829718644163378878528618931469609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1096691822813683702666441075829718644163378878528618931469609 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F03AtanP2 * (q11EdgeS003G004082F03AtanDown ^ 2)) = q11EdgeS003G004082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F03AtanDown ^ 2) 2 q11EdgeS003G004082F03AtanP2 q11EdgeS003G004082F03AtanP3 q11EdgeS003G004082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d2b7629ad36c4920 : q11EdgeS003G004082F03AtanP4 = N3.frac (113095712344381848239462169983830654808693012013670158965122934247055244926228321) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F03AtanP4_exact : (q11EdgeS003G004082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G004082F03AtanP4 = N3.frac (113095712344381848239462169983830654808693012013670158965122934247055244926228321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d2b7629ad36c4920
  have hBridge2 : q11EdgeS003G004082F03AtanP3 = N3.frac (1096691822813683702666441075829718644163378878528618931469609) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_d756dc411aa9f0d6
  have hBridge3 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10155019637 : Int) * (10155019637 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (103124423827855611769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F03AtanDown ^ 2) = (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) := pow_two q11EdgeS003G004082F03AtanDown
  have hBridge10 : (q11EdgeS003G004082F03AtanDown ^ 2) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1096691822813683702666441075829718644163378878528618931469609 : Int) * (103124423827855611769 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (113095712344381848239462169983830654808693012013670158965122934247055244926228321 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F03AtanP3 * (q11EdgeS003G004082F03AtanDown ^ 2)) = N3.frac (113095712344381848239462169983830654808693012013670158965122934247055244926228321) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (113095712344381848239462169983830654808693012013670158965122934247055244926228321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (113095712344381848239462169983830654808693012013670158965122934247055244926228321 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F03AtanP3 * (q11EdgeS003G004082F03AtanDown ^ 2)) = q11EdgeS003G004082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F03AtanDown ^ 2) 3 q11EdgeS003G004082F03AtanP3 q11EdgeS003G004082F03AtanP4 q11EdgeS003G004082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5b4e49b30cf43064 : q11EdgeS003G004082F03AtanP5 = N3.frac (11662930172915275522677182294329325946355037822788218375488755759345838247529254344526662955228709849) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F03AtanP5_exact : (q11EdgeS003G004082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G004082F03AtanP5 = N3.frac (11662930172915275522677182294329325946355037822788218375488755759345838247529254344526662955228709849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5b4e49b30cf43064
  have hBridge2 : q11EdgeS003G004082F03AtanP4 = N3.frac (113095712344381848239462169983830654808693012013670158965122934247055244926228321) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d2b7629ad36c4920
  have hBridge3 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10155019637 : Int) * (10155019637 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (103124423827855611769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F03AtanDown ^ 2) = (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) := pow_two q11EdgeS003G004082F03AtanDown
  have hBridge10 : (q11EdgeS003G004082F03AtanDown ^ 2) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (113095712344381848239462169983830654808693012013670158965122934247055244926228321 : Int) * (103124423827855611769 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (11662930172915275522677182294329325946355037822788218375488755759345838247529254344526662955228709849 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F03AtanP4 * (q11EdgeS003G004082F03AtanDown ^ 2)) = N3.frac (11662930172915275522677182294329325946355037822788218375488755759345838247529254344526662955228709849) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11662930172915275522677182294329325946355037822788218375488755759345838247529254344526662955228709849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (11662930172915275522677182294329325946355037822788218375488755759345838247529254344526662955228709849 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F03AtanP4 * (q11EdgeS003G004082F03AtanDown ^ 2)) = q11EdgeS003G004082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F03AtanDown ^ 2) 4 q11EdgeS003G004082F03AtanP4 q11EdgeS003G004082F03AtanP5 q11EdgeS003G004082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5510a59f9c673ab4 : q11EdgeS003G004082F03AtanP6 = N3.frac (1202732954226400209480012211399637891165931379495365983629749613236277680261656591552005033485957193745475176356490612881) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F03AtanP6_exact : (q11EdgeS003G004082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G004082F03AtanP6 = N3.frac (1202732954226400209480012211399637891165931379495365983629749613236277680261656591552005033485957193745475176356490612881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5510a59f9c673ab4
  have hBridge2 : q11EdgeS003G004082F03AtanP5 = N3.frac (11662930172915275522677182294329325946355037822788218375488755759345838247529254344526662955228709849) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_5b4e49b30cf43064
  have hBridge3 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (10155019637 : Int) * (10155019637 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (103124423827855611769 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082F03AtanDown ^ 2) = (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanDown) := pow_two q11EdgeS003G004082F03AtanDown
  have hBridge10 : (q11EdgeS003G004082F03AtanDown ^ 2) = N3.frac (103124423827855611769) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11662930172915275522677182294329325946355037822788218375488755759345838247529254344526662955228709849 : Int) * (103124423827855611769 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (1202732954226400209480012211399637891165931379495365983629749613236277680261656591552005033485957193745475176356490612881 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082F03AtanP5 * (q11EdgeS003G004082F03AtanDown ^ 2)) = N3.frac (1202732954226400209480012211399637891165931379495365983629749613236277680261656591552005033485957193745475176356490612881) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1202732954226400209480012211399637891165931379495365983629749613236277680261656591552005033485957193745475176356490612881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (1202732954226400209480012211399637891165931379495365983629749613236277680261656591552005033485957193745475176356490612881 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082F03AtanP5 * (q11EdgeS003G004082F03AtanDown ^ 2)) = q11EdgeS003G004082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082F03AtanDown ^ 2) 5 q11EdgeS003G004082F03AtanP5 q11EdgeS003G004082F03AtanP6 q11EdgeS003G004082F03AtanP5_exact hBridge19
def q11EdgeS003G004082F03AtanSeries : QI := ⟨((12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549 : Rat) / (6435 * 2 ^ 494)), ((12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS003G004082F03AtanShifted : QI := ⟨((12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549 : Rat) / (6435 * 2 ^ 494)), ((12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619 : Rat) / (6435 * 2 ^ 494))⟩
def q11EdgeS003G004082F03AtanPositive : QI := ⟨((9629081618219921590640977102018705043493383492813973594280166125863745981853682895864002144012149041515424737987789214349725687360987232594505361694527359069877403009 : Rat) / (122737884521484375 * 2 ^ 494)), ((9629081618225631072337128601266239329484146988097572552478906845428007449420654715255420715083736613942432199577930713816009949377266005068014121372240378477117211263 : Rat) / (122737884521484375 * 2 ^ 494))⟩
def q11EdgeS003G004082F03AtanValue : QI := ⟨((1686507212485 : Rat) / 1099511627776), ((1686507212487 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_416e120cecb46432 : q11EdgeS003G004082F03AtanSeries.lo = N3.frac (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_fe746e849991deae : q11EdgeS003G004082F03AtanSeries.hi = N3.frac (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F03AtanSeries_exact : atser q11EdgeS003G004082F03AtanRatio = q11EdgeS003G004082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082F03AtanRatio q11EdgeS003G004082F03AtanDown q11EdgeS003G004082F03AtanUp q11EdgeS003G004082F03AtanH0 q11EdgeS003G004082F03AtanP6 q11EdgeS003G004082F03AtanSeries
    q11EdgeS003G004082F03AtanDown_exact q11EdgeS003G004082F03AtanUp_exact q11EdgeS003G004082F03AtanH0_exact q11EdgeS003G004082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F03AtanDown = N3.frac (10155019637) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G004082F03AtanUp = N3.frac (40620078549) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G004082F03AtanH0 = N3.frac (1218445440460512632593707350707393883923562430369594879628170504295088212241317695009107939592035274705133422293455579) (((495 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_b34295bcfe14d05d
  have hBridge7 : q11EdgeS003G004082F03AtanP6 = N3.frac (1202732954226400209480012211399637891165931379495365983629749613236277680261656591552005033485957193745475176356490612881) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_5510a59f9c673ab4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (10155019637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10155019637 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G004082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((495 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (10155019637 : Int) * (1218445440460512632593707350707393883923562430369594879628170504295088212241317695009107939592035274705133422293455579 : Int) * (((495 * 2 ^ 418 : Nat) : Int) : Int) = (12373337374489620107075664389064830732337475087398681170358722729500813637957804975573068020409727983427319288095054981332204823 : Int) * 274877906944 * ((495 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanH0) = N3.frac (12373337374489620107075664389064830732337475087398681170358722729500813637957804975573068020409727983427319288095054981332204823) (((495 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (10155019637 : Int) * (1202732954226400209480012211399637891165931379495365983629749613236277680261656591552005033485957193745475176356490612881 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (12213776768236116271090437565763118039479301984169940714261927859807554963841929985361099421772737866226713995796200286212720144197 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanP6) = N3.frac (12213776768236116271090437565763118039479301984169940714261927859807554963841929985361099421772737866226713995796200286212720144197) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (12213776768236116271090437565763118039479301984169940714261927859807554963841929985361099421772737866226713995796200286212720144197 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (12213776768236116271090437565763118039479301984169940714261927859807554963841929985361099421772737866226713995796200286212720144197 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanP6) / (13 : Rat)) = N3.frac (12213776768236116271090437565763118039479301984169940714261927859807554963841929985361099421772737866226713995796200286212720144197) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((12373337374489620107075664389064830732337475087398681170358722729500813637957804975573068020409727983427319288095054981332204823 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (12213776768236116271090437565763118039479301984169940714261927859807554963841929985361099421772737866226713995796200286212720144197 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanH0) - ((q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanP6) / (13 : Rat))) = N3.frac (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((12373337374489620107075664389064830732337475087398681170358722729500813637957804975573068020409727983427319288095054981332204823 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (12213776768236116271090437565763118039479301984169940714261927859807554963841929985361099421772737866226713995796200286212720144197 : Int) * ((495 * 2 ^ 418 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (12153738209293840120999343843873384769399767912649898229356559513596567220296166164922308209574238762697750833311616116316822207708574247608749257385579 : Int) * ((495 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanH0) + ((q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanP6) / (13 : Rat))) = N3.frac (12153738209293840120999343843873384769399767912649898229356559513596567220296166164922308209574238762697750833311616116316822207708574247608749257385579) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((40620078549 : Int) * 274877906944 - (10155019637 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G004082F03AtanUp - q11EdgeS003G004082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((12153738209293840120999343843873384769399767912649898229356559513596567220296166164922308209574238762697750833311616116316822207708574247608749257385579 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 494 : Nat) : Int)) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanH0) + ((q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G004082F03AtanUp - q11EdgeS003G004082F03AtanDown)) = N3.frac (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G004082F03AtanSeries.lo = N3.frac (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_416e120cecb46432
  have hBridge52 : q11EdgeS003G004082F03AtanSeries.hi = N3.frac (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fe746e849991deae
  have hInt53 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanH0) - ((q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanP6) / (13 : Rat))) = q11EdgeS003G004082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanH0) + ((q11EdgeS003G004082F03AtanDown * q11EdgeS003G004082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G004082F03AtanUp - q11EdgeS003G004082F03AtanDown)) = q11EdgeS003G004082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7187098289a83c72 : q11EdgeS003G004082F03AtanShifted.lo = N3.frac (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_adb10b4f5b8089ed : q11EdgeS003G004082F03AtanShifted.hi = N3.frac (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619) (((6435 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F03AtanShifted_exact : atanS q11EdgeS003G004082F03AtanReduced = q11EdgeS003G004082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082F03AtanReduced q11EdgeS003G004082F03AtanRatio q11EdgeS003G004082F03AtanIndex q11EdgeS003G004082F03AtanSeries q11EdgeS003G004082F03AtanShifted
    q11EdgeS003G004082F03AtanIndex_exact q11EdgeS003G004082F03AtanRatio_exact q11EdgeS003G004082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F03AtanSeries.lo = N3.frac (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_416e120cecb46432
  have hBridge5 : q11EdgeS003G004082F03AtanSeries.hi = N3.frac (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fe746e849991deae
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt8 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt9 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G004082F03AtanSeries.lo) = N3.frac (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt13 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt14 : ((0 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) + (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619 : Int) * 1) * (((6435 * 2 ^ 494 : Nat) : Int) : Int) = (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619 : Int) * 1 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G004082F03AtanSeries.hi) = N3.frac (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619) (((6435 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G004082F03AtanShifted.lo = N3.frac (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7187098289a83c72
  have hBridge17 : q11EdgeS003G004082F03AtanShifted.hi = N3.frac (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_adb10b4f5b8089ed
  have hInt18 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt19 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt20 : (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G004082F03AtanSeries.lo) = q11EdgeS003G004082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt23 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt24 : (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) = (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G004082F03AtanSeries.hi) = q11EdgeS003G004082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G004082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a84e512adc9e909d : q11EdgeS003G004082F03AtanPositive.lo = N3.frac (9629081618219921590640977102018705043493383492813973594280166125863745981853682895864002144012149041515424737987789214349725687360987232594505361694527359069877403009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_19ebfdf3eb5fce46 : q11EdgeS003G004082F03AtanPositive.hi = N3.frac (9629081618225631072337128601266239329484146988097572552478906845428007449420654715255420715083736613942432199577930713816009949377266005068014121372240378477117211263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G004082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082F03AtanPositive_exact : atanP q11EdgeS003G004082F03AtanMagnitude = q11EdgeS003G004082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082F03AtanMagnitude q11EdgeS003G004082F03AtanReduced q11EdgeS003G004082F03AtanShifted q11EdgeS003G004082F03AtanPositive
    q11EdgeS003G004082F03AtanReduced_exact q11EdgeS003G004082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F03AtanMagnitude = N3.frac (2473804772473911188647) (91391615725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt7 : (1 : Int) * 91391615725000000000 < (2473804772473911188647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2382413156748911188646 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082F03AtanShifted.lo = N3.frac (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7187098289a83c72
  have hBridge24 : q11EdgeS003G004082F03AtanShifted.hi = N3.frac (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619) (((6435 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_adb10b4f5b8089ed
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt33 : ((157079632679489661923 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (12153738209593181381213246585677218286440363700078101887342024583542896143926720649338930010316897285023707220152160553215146870428721137943477917312619 : Int) * 100000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9629081618219921590640977102018705043493383492813973594280166125863745981853682895864002144012149041515424737987789214349725687360987232594505361694527359069877403009 : Int) * 100000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082F03AtanShifted.hi) = N3.frac (9629081618219921590640977102018705043493383492813973594280166125863745981853682895864002144012149041515424737987789214349725687360987232594505361694527359069877403009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((6435 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt42 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt43 : ((314159265358979323847 : Int) * ((6435 * 2 ^ 494 : Nat) : Int) - (12153738209293840108907704843319629661020234722544411370272050549268325913176857583712828795370728077190262405756605628752375351870335964258156314630549 : Int) * 200000000000000000000) * (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) = (9629081618225631072337128601266239329484146988097572552478906845428007449420654715255420715083736613942432199577930713816009949377266005068014121372240378477117211263 : Int) * 200000000000000000000 * ((6435 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082F03AtanShifted.lo) = N3.frac (9629081618225631072337128601266239329484146988097572552478906845428007449420654715255420715083736613942432199577930713816009949377266005068014121372240378477117211263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082F03AtanPositive.lo = N3.frac (9629081618219921590640977102018705043493383492813973594280166125863745981853682895864002144012149041515424737987789214349725687360987232594505361694527359069877403009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a84e512adc9e909d
  have hBridge46 : q11EdgeS003G004082F03AtanPositive.hi = N3.frac (9629081618225631072337128601266239329484146988097572552478906845428007449420654715255420715083736613942432199577930713816009949377266005068014121372240378477117211263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19ebfdf3eb5fce46
  have hInt47 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt48 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt49 : (9629081618219921590640977102018705043493383492813973594280166125863745981853682895864002144012149041515424737987789214349725687360987232594505361694527359069877403009 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9629081618219921590640977102018705043493383492813973594280166125863745981853682895864002144012149041515424737987789214349725687360987232594505361694527359069877403009 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082F03AtanShifted.hi) = q11EdgeS003G004082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt52 : (((122737884521484375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt53 : (9629081618225631072337128601266239329484146988097572552478906845428007449420654715255420715083736613942432199577930713816009949377266005068014121372240378477117211263 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) = (9629081618225631072337128601266239329484146988097572552478906845428007449420654715255420715083736613942432199577930713816009949377266005068014121372240378477117211263 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082F03AtanShifted.lo) = q11EdgeS003G004082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082F03AtanValue_exact : atanI q11EdgeS003G004082F03AtanArgument = q11EdgeS003G004082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082F03AtanArgument q11EdgeS003G004082F03AtanMagnitude q11EdgeS003G004082F03AtanPositive q11EdgeS003G004082F03AtanValue
    q11EdgeS003G004082F03AtanMagnitude_exact q11EdgeS003G004082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F03AtanArgument = N3.frac (2473804772473911188647) (91391615725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt7 : (0 : Int) * 91391615725000000000 ≤ (2473804772473911188647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2473804772473911188647 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082F03AtanPositive.lo = N3.frac (9629081618219921590640977102018705043493383492813973594280166125863745981853682895864002144012149041515424737987789214349725687360987232594505361694527359069877403009) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a84e512adc9e909d
  have hBridge10 : q11EdgeS003G004082F03AtanPositive.hi = N3.frac (9629081618225631072337128601266239329484146988097572552478906845428007449420654715255420715083736613942432199577930713816009949377266005068014121372240378477117211263) (((122737884521484375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_19ebfdf3eb5fce46
  have hInt11 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt12 : (1686507212485 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) ≤ (9629081618219921590640977102018705043493383492813973594280166125863745981853682895864002144012149041515424737987789214349725687360987232594505361694527359069877403009 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4875399597459290721759211188546094615195875137861341226483598649294381167515392630981973994110264013681000356064388958860221147702599721746662753887340711185150377984 rfl
  have hInt13 : (9629081618219921590640977102018705043493383492813973594280166125863745981853682895864002144012149041515424737987789214349725687360987232594505361694527359069877403009 : Int) * 1099511627776 < ((1686507212485 : Int)+1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1402241627941774906034719490741100752770446439653999197197237299202264813517479795728704060018976872073214113237564671868593765889969064486455146912659288814849622015 rfl
  have hBridge14 : (rdn q11EdgeS003G004082F03AtanPositive.lo) = N3.frac (1686507212485) 1099511627776 := root129_rdn_cert (1686507212485 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((122737884521484375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 122737884521484375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 122737884521484374)
  have hInt16 : ((1686507212487 : Int)-1) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) < (9629081618225631072337128601266239329484146988097572552478906845428007449420654715255420715083736613942432199577930713816009949377266005068014121372240378477117211263 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4875399885551037466324542453333182847538742845021190284277418340633550620661434968948492323732292165401063319106079487980967166652789126950579970529460923726810841087 rfl
  have hInt17 : (9629081618225631072337128601266239329484146988097572552478906845428007449420654715255420715083736613942432199577930713816009949377266005068014121372240378477117211263 : Int) * 1099511627776 ≤ (1686507212487 : Int) * ((122737884521484375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1402241339850028161469388225954012520427578732494150139403417607863095360371437457762185730396948720353151150195874142747847746939779659282537930270539076273189158912 rfl
  have hBridge18 : (rup q11EdgeS003G004082F03AtanPositive.hi) = N3.frac (1686507212487) 1099511627776 := root129_rup_cert (1686507212487 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082F03AtanValue.lo = N3.frac (1686507212485) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G004082F03AtanValue.hi = N3.frac (1686507212487) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1686507212485 : Int) * 1099511627776 = (1686507212485 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082F03AtanPositive.lo) = q11EdgeS003G004082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1686507212487 : Int) * 1099511627776 = (1686507212487 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082F03AtanPositive.hi) = q11EdgeS003G004082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082F03 : EV := ⟨⟨((5365333815721 : Rat) / 1099511627776), ((335333363483 : Rat) / 68719476736)⟩, ⟨((1949187563727 : Rat) / 1099511627776), ((121824222733 : Rat) / 68719476736)⟩, ⟨((1686507212485 : Rat) / 1099511627776), ((1686507212487 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G004082F03AtU_exact : edge q11EdgeS003G004082F03U q11EdgeS003G004082Y = q11EdgeS003G004082F03 := by
  refine q11Edge082_exact q11EdgeS003G004082F03U q11EdgeS003G004082Y q11EdgeS003G004082F03LogArgument q11EdgeS003G004082F03AtanArgument q11EdgeS003G004082F03LogValue q11EdgeS003G004082F03AtanValue q11EdgeS003G004082F03
    q11EdgeS003G004082F03LogArgument_exact q11EdgeS003G004082F03AtanArgument_exact q11EdgeS003G004082F03LogValue_exact q11EdgeS003G004082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082F03U = N3.frac (7421414317421733565941) (1261467645059924045000) := rfl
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
  have hInt18 : (0 : Int) * 1261467645059924045000 ≤ (7421414317421733565941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7421414317421733565941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082F03LogValue.lo = N3.frac (1949187563727) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G004082F03LogValue.hi = N3.frac (121824222733) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1949187563727 : Int) * (1099511627776 : Int) = (1949187563727 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F03LogValue.lo) = N3.frac (1949187563727) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (121824222733 : Int) * (68719476736 : Int) = (121824222733 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F03LogValue.hi) = N3.frac (121824222733) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082F03AtanValue.lo = N3.frac (1686507212485) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G004082F03AtanValue.hi = N3.frac (1686507212487) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1949187563727 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (849675935951 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F03LogValue.lo) - (1 : Rat)) = N3.frac (849675935951) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1386998343806594491780872273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (7421414317421733565941 : Int) * (849675935951 : Int) * (1386998343806594491780872273920000 : Int) = (6305797156235463272829871951044891 : Int) * 1261467645059924045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F03LogValue.lo) - (1 : Rat))) = N3.frac (6305797156235463272829871951044891) (1386998343806594491780872273920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (1686507212485 : Int) * (4334369824395607786815225856 : Int) = (1444993303883156646812109375 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082F03AtanValue.lo) = N3.frac (1444993303883156646812109375) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1386998343806594491780872273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1386998343806594491780872273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((6305797156235463272829871951044891 : Int) * 4334369824395607786815225856 + (1444993303883156646812109375 : Int) * 1386998343806594491780872273920000) * (1386998343806594491780872273920000 : Int) = (6768195013478073399809746951044891 : Int) * 1386998343806594491780872273920000 * 4334369824395607786815225856 := rfl
  have hBridge57 : ((q11EdgeS003G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F03AtanValue.lo)) = N3.frac (6768195013478073399809746951044891) (1386998343806594491780872273920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((121824222733 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (53104745997 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F03LogValue.hi) - (1 : Rat)) = N3.frac (53104745997) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86687396487912155736304517120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (7421414317421733565941 : Int) * (53104745997 : Int) * (86687396487912155736304517120000 : Int) = (394112322265180292946705855288177 : Int) * 1261467645059924045000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS003G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F03LogValue.hi) - (1 : Rat))) = N3.frac (394112322265180292946705855288177) (86687396487912155736304517120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (1686507212487 : Int) * (4334369824395607786815225856 : Int) = (1444993303884870239606953125 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082F03AtanValue.hi) = N3.frac (1444993303884870239606953125) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86687396487912155736304517120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86687396487912155736304517120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((394112322265180292946705855288177 : Int) * 4334369824395607786815225856 + (1444993303884870239606953125 : Int) * 86687396487912155736304517120000) * (86687396487912155736304517120000 : Int) = (423012188342877697738844917788177 : Int) * 86687396487912155736304517120000 * 4334369824395607786815225856 := rfl
  have hBridge77 : ((q11EdgeS003G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F03AtanValue.hi)) = N3.frac (423012188342877697738844917788177) (86687396487912155736304517120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1386998343806594491780872273920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5365333815721 : Int) * 1386998343806594491780872273920000 ≤ (6768195013478073399809746951044891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139690480013108821093573162172416 rfl
  have hInt80 : (6768195013478073399809746951044891 : Int) * 1099511627776 < ((5365333815721 : Int)+1) * 1386998343806594491780872273920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1247307863793485670687299111747583 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F03AtanValue.lo))) = N3.frac (5365333815721) 1099511627776 := root129_rdn_cert (5365333815721 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86687396487912155736304517120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5365333815728 : Int)-1) * 86687396487912155736304517120000 < (423012188342877697738844917788177 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36284288671704041827594091364351 rfl
  have hInt84 : (423012188342877697738844917788177 : Int) * 1099511627776 ≤ (5365333815728 : Int) * 86687396487912155736304517120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50403107816208113908710425755648 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F03AtanValue.hi))) = N3.frac (5365333815728) 1099511627776 := root129_rup_cert (5365333815728 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082F03.g.lo = N3.frac (5365333815721) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5365333815721 : Int) * 1099511627776 = (5365333815721 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F03AtanValue.lo))) = q11EdgeS003G004082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082F03.g.hi = N3.frac (335333363483) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5365333815728 : Int) * 68719476736 = (335333363483 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082F03AtanValue.hi))) = q11EdgeS003G004082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082F03.l.lo = N3.frac (1949187563727) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1949187563727 : Int) * 1099511627776 = (1949187563727 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F03LogValue.lo) = q11EdgeS003G004082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082F03.l.hi = N3.frac (121824222733) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (121824222733 : Int) * 68719476736 = (121824222733 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082F03LogValue.hi) = q11EdgeS003G004082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082F03.a.lo = N3.frac (1686507212485) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1686507212485 : Int) * 1099511627776 = (1686507212485 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G004082F03AtanValue.lo = q11EdgeS003G004082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082F03.a.hi = N3.frac (1686507212487) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1686507212487 : Int) * 1099511627776 = (1686507212487 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G004082F03AtanValue.hi = q11EdgeS003G004082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082F03_exact : edge (q11EdgeS003G004082X + frequencyEdge 3) q11EdgeS003G004082Y = q11EdgeS003G004082F03 := by
  rw [q11EdgeS003G004082F03U_exact]
  exact q11EdgeS003G004082F03AtU_exact

end Li2Lean.P0.Q11Data
end
