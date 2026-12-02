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
def q11EdgeS003G004082P02U : Rat := ((2375543737182037385941 : Rat) / 1261467645059924045000)
def q11EdgeS003G004082P02LogArgument : Rat := ((5718379894088235318657751412914232584455481 : Rat) / 1591300619533030512853638941169162025000000)
def q11EdgeS003G004082P02AtanArgument : Rat := ((2375543737182037385941 : Rat) / 274174847175000000000)
theorem q11EdgeS003G004082P02U_exact : q11EdgeS003G004082X - pinnedEdge 2 = q11EdgeS003G004082P02U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : pinnedEdge 2 = N3.frac (16) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 32 - (16 : Int) * 1261467645059924045000) * (1261467645059924045000 : Int) = (2375543737182037385941 : Int) * 1261467645059924045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G004082X - pinnedEdge 2) = N3.frac (2375543737182037385941) (1261467645059924045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082P02U = N3.frac (2375543737182037385941) (1261467645059924045000) := rfl
  have hInt9 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2375543737182037385941 : Int) * 1261467645059924045000 = (2375543737182037385941 : Int) * 1261467645059924045000 := rfl
  have hBridge12 : (q11EdgeS003G004082X - pinnedEdge 2) = q11EdgeS003G004082P02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082P02LogArgument_exact : q11EdgeS003G004082P02U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082P02LogArgument := by
  have hBridge1 : q11EdgeS003G004082P02U = N3.frac (2375543737182037385941) (1261467645059924045000) := rfl
  have hInt2 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2375543737182037385941 : Int) * (2375543737182037385941 : Int) * (1591300619533030512853638941169162025000000 : Int) = (5643208047264800713177126412914232584455481 : Int) * 1261467645059924045000 * 1261467645059924045000 := rfl
  have hBridge6 : (q11EdgeS003G004082P02U * q11EdgeS003G004082P02U) = N3.frac (5643208047264800713177126412914232584455481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02U ^ 2) = (q11EdgeS003G004082P02U * q11EdgeS003G004082P02U) := pow_two q11EdgeS003G004082P02U
  have hBridge8 : (q11EdgeS003G004082P02U ^ 2) = N3.frac (5643208047264800713177126412914232584455481) (1591300619533030512853638941169162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((5643208047264800713177126412914232584455481 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 1591300619533030512853638941169162025000000) * (1591300619533030512853638941169162025000000 : Int) = (5718379894088235318657751412914232584455481 : Int) * 1591300619533030512853638941169162025000000 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082P02U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (5718379894088235318657751412914232584455481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082P02LogArgument = N3.frac (5718379894088235318657751412914232584455481) (1591300619533030512853638941169162025000000) := rfl
  have hInt23 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5718379894088235318657751412914232584455481 : Int) * 1591300619533030512853638941169162025000000 = (5718379894088235318657751412914232584455481 : Int) * 1591300619533030512853638941169162025000000 := rfl
  have hBridge26 : ((q11EdgeS003G004082P02U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082P02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082P02AtanArgument_exact : q11EdgeS003G004082P02U / q11EdgeS003G004082Y = q11EdgeS003G004082P02AtanArgument := by
  have hBridge1 : q11EdgeS003G004082P02U = N3.frac (2375543737182037385941) (1261467645059924045000) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2375543737182037385941 : Int) * 252293529011984809 * (274174847175000000000 : Int) = (2375543737182037385941 : Int) * 1261467645059924045000 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082P02U / q11EdgeS003G004082Y) = N3.frac (2375543737182037385941) (274174847175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082P02AtanArgument = N3.frac (2375543737182037385941) (274174847175000000000) := rfl
  have hInt10 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2375543737182037385941 : Int) * 274174847175000000000 = (2375543737182037385941 : Int) * 274174847175000000000 := rfl
  have hBridge13 : (q11EdgeS003G004082P02U / q11EdgeS003G004082Y) = q11EdgeS003G004082P02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082P02LogK : Int := 2
def q11EdgeS003G004082P02LogDown : Rat := ((246945215301 : Rat) / 274877906944)
def q11EdgeS003G004082P02LogUp : Rat := ((987780861205 : Rat) / 1099511627776)
def q11EdgeS003G004082P02LogY : Rat := ((-27932691643 : Rat) / 521823122245)
theorem q11EdgeS003G004082P02LogK_exact : logRed q11EdgeS003G004082P02LogArgument = q11EdgeS003G004082P02LogK := by
  have hBridge1 : q11EdgeS003G004082P02LogArgument = N3.frac (5718379894088235318657751412914232584455481) (1591300619533030512853638941169162025000000) := rfl
  have hInt2 : (1591300619533030512853638941169162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-332467097304250246236183701561118842657079 : Int) * 5718379894088235318657751412914232584455481 + (1194729104817670206432106286840451813819217 : Int) * 1591300619533030512853638941169162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082P02LogArgument.num = (5718379894088235318657751412914232584455481 : Int) ∧ q11EdgeS003G004082P02LogArgument.den = (1591300619533030512853638941169162025000000 : Nat) := N3.canonical hInt2 (-332467097304250246236183701561118842657079) (1194729104817670206432106286840451813819217) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 5718379894088235318657751412914232584455481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (5718379894088235318657751412914232584455481 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 5718379894088235318657751412914232584455481 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1591300619533030512853638941169162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1591300619533030512853638941169162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1591300619533030512853638941169162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6365202478132122051414555764676648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5718379894088235318657751412914232584455481 : Int) * 1 * (6365202478132122051414555764676648100000000 : Int) = (5718379894088235318657751412914232584455481 : Int) * 1591300619533030512853638941169162025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082P02LogArgument / pow2z (2 : Int)) = N3.frac (5718379894088235318657751412914232584455481) (6365202478132122051414555764676648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6365202478132122051414555764676648100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6365202478132122051414555764676648099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (5718379894088235318657751412914232584455481 : Int) * 3 ≤ (4 : Int) * 6365202478132122051414555764676648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8305670230263782249684968819963894646633557 rfl
  have hBridge42 : (q11EdgeS003G004082P02LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6365202478132122051414555764676648100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6365202478132122051414555764676648099999999 rfl
  have hInt45 : (2 : Int) * 6365202478132122051414555764676648100000000 ≤ (5718379894088235318657751412914232584455481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4424734726000461853144142709389401553366443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G004082P02LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G004082P02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082P02LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5718379894088235318657751412914232584455481 : Int) - (Nat.log2 1591300619533030512853638941169162025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G004082P02LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G004082P02LogDown_exact : rdn (q11EdgeS003G004082P02LogArgument / pow2z q11EdgeS003G004082P02LogK) = q11EdgeS003G004082P02LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G004082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P02LogArgument = N3.frac (5718379894088235318657751412914232584455481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6365202478132122051414555764676648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5718379894088235318657751412914232584455481 : Int) * 1 * (6365202478132122051414555764676648100000000 : Int) = (5718379894088235318657751412914232584455481 : Int) * 1591300619533030512853638941169162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P02LogArgument / pow2z q11EdgeS003G004082P02LogK) = N3.frac (5718379894088235318657751412914232584455481) (6365202478132122051414555764676648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6365202478132122051414555764676648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (987780861204 : Int) * 6365202478132122051414555764676648100000000 ≤ (5718379894088235318657751412914232584455481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3323597346409259799909554006454996515040256 rfl
  have hInt18 : (5718379894088235318657751412914232584455481 : Int) * 1099511627776 < ((987780861204 : Int)+1) * 6365202478132122051414555764676648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3041605131722862251505001758221651584959743 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082P02LogArgument / pow2z q11EdgeS003G004082P02LogK)) = N3.frac (987780861204) 1099511627776 := root129_rdn_cert (987780861204 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P02LogDown = N3.frac (246945215301) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (987780861204 : Int) * 274877906944 = (246945215301 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082P02LogArgument / pow2z q11EdgeS003G004082P02LogK)) = q11EdgeS003G004082P02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P02LogUp_exact : rup (q11EdgeS003G004082P02LogArgument / pow2z q11EdgeS003G004082P02LogK) = q11EdgeS003G004082P02LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P02LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G004082P02LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P02LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P02LogArgument = N3.frac (5718379894088235318657751412914232584455481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6365202478132122051414555764676648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5718379894088235318657751412914232584455481 : Int) * 1 * (6365202478132122051414555764676648100000000 : Int) = (5718379894088235318657751412914232584455481 : Int) * 1591300619533030512853638941169162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P02LogArgument / pow2z q11EdgeS003G004082P02LogK) = N3.frac (5718379894088235318657751412914232584455481) (6365202478132122051414555764676648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6365202478132122051414555764676648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((987780861205 : Int)-1) * 6365202478132122051414555764676648100000000 < (5718379894088235318657751412914232584455481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3323597346409259799909554006454996515040255 rfl
  have hInt18 : (5718379894088235318657751412914232584455481 : Int) * 1099511627776 ≤ (987780861205 : Int) * 6365202478132122051414555764676648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3041605131722862251505001758221651584959744 rfl
  have hBridge19 : (rup (q11EdgeS003G004082P02LogArgument / pow2z q11EdgeS003G004082P02LogK)) = N3.frac (987780861205) 1099511627776 := root129_rup_cert (987780861205 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P02LogUp = N3.frac (987780861205) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (987780861205 : Int) * 1099511627776 = (987780861205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082P02LogArgument / pow2z q11EdgeS003G004082P02LogK)) = q11EdgeS003G004082P02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P02LogY_exact : logCoordinate q11EdgeS003G004082P02LogDown = q11EdgeS003G004082P02LogY := by
  have hBridge1 : q11EdgeS003G004082P02LogDown = N3.frac (246945215301) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((246945215301 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-27932691643 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082P02LogDown - (1 : Rat)) = N3.frac (-27932691643) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((246945215301 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (521823122245 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082P02LogDown + (1 : Rat)) = N3.frac (521823122245) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-27932691643 : Int) * 274877906944 * (521823122245 : Int) = (-27932691643 : Int) * 274877906944 * (521823122245 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082P02LogDown - (1 : Rat)) / (q11EdgeS003G004082P02LogDown + (1 : Rat))) = N3.frac (-27932691643) (521823122245) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082P02LogDown = ((q11EdgeS003G004082P02LogDown - (1 : Rat)) / (q11EdgeS003G004082P02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082P02LogDown = N3.frac (-27932691643) (521823122245) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hInt23 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-27932691643 : Int) * 521823122245 = (-27932691643 : Int) * 521823122245 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082P02LogDown = q11EdgeS003G004082P02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082P02LogH0 : Rat := ((1038440801327179074603007378671985122803692837185509839750550889330197479302985279144480959265283362240494348974884403612 : Rat) / 1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125)
def q11EdgeS003G004082P02LogH1 : Rat := ((1272172681343031110314297378491461929011762158338501248576182719058947372483375081882055215269863 : Rat) / 3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125)
def q11EdgeS003G004082P02LogH2 : Rat := ((2804097312600096679576123890939515953858774101665166290412017769441842912 : Rat) / 13991785821963574346433243427750557094100219636711910616922082418360828125)
def q11EdgeS003G004082P02LogH3 : Rat := ((7356945377675581068820951453861159922867714408063 : Rat) / 51383834546620281059301390794808628864510356433125)
def q11EdgeS003G004082P02LogH4 : Rat := ((3002315197366528650595316 : Rat) / 26957637720042501170162475)
def q11EdgeS003G004082P02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P02LogP1 : Rat := ((780235262422922039449 : Rat) / 272299370909520213840025)
def q11EdgeS003G004082P02LogP2 : Rat := ((608767064728166020688992752727701512223601 : Rat) / 74146947397720463289035195952104803556292000625)
def q11EdgeS003G004082P02LogP3 : Rat := ((474981530502612582495991047203850947176757610126188737830835849 : Rat) / 20190167131260569042472212738456792343578960514735801756020320950015625)
def q11EdgeS003G004082P02LogP4 : Rat := ((370597339097747077569028504076684303729303505673905420088590475572419715619421407201 : Rat) / 5497769808400325382796643629635451813742630062668306872705239460139374390543793709365000390625)
def q11EdgeS003G004082P02LogP5 : Rat := ((289153112124167317142397097570412981833245634249921677049954876323553274975129315761463223508816414672249 : Rat) / 1497039260232762081310032113196240037942355319178594112021741534300269519485396567347767119203206966985667656259765625)
def q11EdgeS003G004082P02LogP6 : Rat := ((225607454318604287115013501017664095577960948907445443640503331042966440419357779413910772672111861498461202569553633983550801 : Rat) / 407642848788234636194425121451554542684023525724610723682754574892355520844867581159308996895078405908213367033473083145884537529687744140625)
theorem q11EdgeS003G004082P02LogH6_exact : hsum (q11EdgeS003G004082P02LogY ^ 2) 6 0 = q11EdgeS003G004082P02LogH6 := by
  have hBridge1 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hInt2 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27932691643 : Int) * (-27932691643 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 521823122245 * 521823122245 := rfl
  have hBridge6 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02LogY ^ 2) = (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) := pow_two q11EdgeS003G004082P02LogY
  have hBridge8 : (q11EdgeS003G004082P02LogY ^ 2) = N3.frac (780235262422922039449) (272299370909520213840025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082P02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082P02LogH5_exact : hsum (q11EdgeS003G004082P02LogY ^ 2) 5 1 = q11EdgeS003G004082P02LogH5 := by
  have hBridge1 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hInt2 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27932691643 : Int) * (-27932691643 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 521823122245 * 521823122245 := rfl
  have hBridge6 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02LogY ^ 2) = (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) := pow_two q11EdgeS003G004082P02LogY
  have hBridge8 : (q11EdgeS003G004082P02LogY ^ 2) = N3.frac (780235262422922039449) (272299370909520213840025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (780235262422922039449 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 272299370909520213840025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH6)) = q11EdgeS003G004082P02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P02LogY ^ 2) 5 0 q11EdgeS003G004082P02LogH6 q11EdgeS003G004082P02LogH5 q11EdgeS003G004082P02LogH6_exact hBridge32
theorem q11EdgeS003G004082P02LogH4_exact : hsum (q11EdgeS003G004082P02LogY ^ 2) 4 2 = q11EdgeS003G004082P02LogH4 := by
  have hBridge1 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hInt2 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27932691643 : Int) * (-27932691643 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 521823122245 * 521823122245 := rfl
  have hBridge6 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02LogY ^ 2) = (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) := pow_two q11EdgeS003G004082P02LogY
  have hBridge8 : (q11EdgeS003G004082P02LogY ^ 2) = N3.frac (780235262422922039449) (272299370909520213840025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P02LogH4 = N3.frac (3002315197366528650595316) (26957637720042501170162475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2995293080004722352240275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (780235262422922039449 : Int) * (1 : Int) * (2995293080004722352240275 : Int) = (780235262422922039449 : Int) * 272299370909520213840025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH5) = N3.frac (780235262422922039449) (2995293080004722352240275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2995293080004722352240275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (26957637720042501170162475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2995293080004722352240275 + (780235262422922039449 : Int) * 9) * (26957637720042501170162475 : Int) = (3002315197366528650595316 : Int) * 9 * 2995293080004722352240275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH5)) = N3.frac (3002315197366528650595316) (26957637720042501170162475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (26957637720042501170162475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26957637720042501170162475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3002315197366528650595316 : Int) * 26957637720042501170162475 = (3002315197366528650595316 : Int) * 26957637720042501170162475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH5)) = q11EdgeS003G004082P02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P02LogY ^ 2) 4 1 q11EdgeS003G004082P02LogH5 q11EdgeS003G004082P02LogH4 q11EdgeS003G004082P02LogH5_exact hBridge32
theorem q11EdgeS003G004082P02LogH3_exact : hsum (q11EdgeS003G004082P02LogY ^ 2) 3 3 = q11EdgeS003G004082P02LogH3 := by
  have hBridge1 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hInt2 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27932691643 : Int) * (-27932691643 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 521823122245 * 521823122245 := rfl
  have hBridge6 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02LogY ^ 2) = (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) := pow_two q11EdgeS003G004082P02LogY
  have hBridge8 : (q11EdgeS003G004082P02LogY ^ 2) = N3.frac (780235262422922039449) (272299370909520213840025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P02LogH3 = N3.frac (7356945377675581068820951453861159922867714408063) (51383834546620281059301390794808628864510356433125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P02LogH4 = N3.frac (3002315197366528650595316) (26957637720042501170162475) := rfl
  have hInt19 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26957637720042501170162475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7340547792374325865614484399258375552072908061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (780235262422922039449 : Int) * (3002315197366528650595316 : Int) * (7340547792374325865614484399258375552072908061875 : Int) = (2342512185893600458066722086112052970686620884 : Int) * 272299370909520213840025 * 26957637720042501170162475 := rfl
  have hBridge23 : ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH4) = N3.frac (2342512185893600458066722086112052970686620884) (7340547792374325865614484399258375552072908061875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7340547792374325865614484399258375552072908061875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51383834546620281059301390794808628864510356433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7340547792374325865614484399258375552072908061875 + (2342512185893600458066722086112052970686620884 : Int) * 7) * (51383834546620281059301390794808628864510356433125 : Int) = (7356945377675581068820951453861159922867714408063 : Int) * 7 * 7340547792374325865614484399258375552072908061875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH4)) = N3.frac (7356945377675581068820951453861159922867714408063) (51383834546620281059301390794808628864510356433125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51383834546620281059301390794808628864510356433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51383834546620281059301390794808628864510356433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7356945377675581068820951453861159922867714408063 : Int) * 51383834546620281059301390794808628864510356433125 = (7356945377675581068820951453861159922867714408063 : Int) * 51383834546620281059301390794808628864510356433125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH4)) = q11EdgeS003G004082P02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P02LogY ^ 2) 3 2 q11EdgeS003G004082P02LogH4 q11EdgeS003G004082P02LogH3 q11EdgeS003G004082P02LogH4_exact hBridge32
theorem q11EdgeS003G004082P02LogH2_exact : hsum (q11EdgeS003G004082P02LogY ^ 2) 2 4 = q11EdgeS003G004082P02LogH2 := by
  have hBridge1 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hInt2 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27932691643 : Int) * (-27932691643 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 521823122245 * 521823122245 := rfl
  have hBridge6 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02LogY ^ 2) = (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) := pow_two q11EdgeS003G004082P02LogY
  have hBridge8 : (q11EdgeS003G004082P02LogY ^ 2) = N3.frac (780235262422922039449) (272299370909520213840025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P02LogH2 = N3.frac (2804097312600096679576123890939515953858774101665166290412017769441842912) (13991785821963574346433243427750557094100219636711910616922082418360828125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P02LogH3 = N3.frac (7356945377675581068820951453861159922867714408063) (51383834546620281059301390794808628864510356433125) := rfl
  have hInt19 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51383834546620281059301390794808628864510356433125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13991785821963574346433243427750557094100219636711910616922082418360828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (780235262422922039449 : Int) * (7356945377675581068820951453861159922867714408063 : Int) * (13991785821963574346433243427750557094100219636711910616922082418360828125 : Int) = (5740148207381810289475205389404535038730174322784167027601285769677287 : Int) * 272299370909520213840025 * 51383834546620281059301390794808628864510356433125 := rfl
  have hBridge23 : ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH3) = N3.frac (5740148207381810289475205389404535038730174322784167027601285769677287) (13991785821963574346433243427750557094100219636711910616922082418360828125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13991785821963574346433243427750557094100219636711910616922082418360828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13991785821963574346433243427750557094100219636711910616922082418360828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13991785821963574346433243427750557094100219636711910616922082418360828125 + (5740148207381810289475205389404535038730174322784167027601285769677287 : Int) * 5) * (13991785821963574346433243427750557094100219636711910616922082418360828125 : Int) = (2804097312600096679576123890939515953858774101665166290412017769441842912 : Int) * 5 * 13991785821963574346433243427750557094100219636711910616922082418360828125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH3)) = N3.frac (2804097312600096679576123890939515953858774101665166290412017769441842912) (13991785821963574346433243427750557094100219636711910616922082418360828125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13991785821963574346433243427750557094100219636711910616922082418360828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13991785821963574346433243427750557094100219636711910616922082418360828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2804097312600096679576123890939515953858774101665166290412017769441842912 : Int) * 13991785821963574346433243427750557094100219636711910616922082418360828125 = (2804097312600096679576123890939515953858774101665166290412017769441842912 : Int) * 13991785821963574346433243427750557094100219636711910616922082418360828125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH3)) = q11EdgeS003G004082P02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P02LogY ^ 2) 2 3 q11EdgeS003G004082P02LogH3 q11EdgeS003G004082P02LogH2 q11EdgeS003G004082P02LogH3_exact hBridge32
theorem q11EdgeS003G004082P02LogH1_exact : hsum (q11EdgeS003G004082P02LogY ^ 2) 1 5 = q11EdgeS003G004082P02LogH1 := by
  have hBridge1 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hInt2 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27932691643 : Int) * (-27932691643 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 521823122245 * 521823122245 := rfl
  have hBridge6 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02LogY ^ 2) = (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) := pow_two q11EdgeS003G004082P02LogY
  have hBridge8 : (q11EdgeS003G004082P02LogY ^ 2) = N3.frac (780235262422922039449) (272299370909520213840025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P02LogH1 = N3.frac (1272172681343031110314297378491461929011762158338501248576182719058947372483375081882055215269863) (3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P02LogH2 = N3.frac (2804097312600096679576123890939515953858774101665166290412017769441842912) (13991785821963574346433243427750557094100219636711910616922082418360828125) := rfl
  have hInt19 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13991785821963574346433243427750557094100219636711910616922082418360828125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (780235262422922039449 : Int) * (2804097312600096679576123890939515953858774101665166290412017769441842912 : Int) * (3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125 : Int) = (2187855602555946888272700045672560037214613862122360981272403766751888267758735018740125035488 : Int) * 272299370909520213840025 * 13991785821963574346433243427750557094100219636711910616922082418360828125 := rfl
  have hBridge23 : ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH2) = N3.frac (2187855602555946888272700045672560037214613862122360981272403766751888267758735018740125035488) (3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125 + (2187855602555946888272700045672560037214613862122360981272403766751888267758735018740125035488 : Int) * 3) * (3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125 : Int) = (1272172681343031110314297378491461929011762158338501248576182719058947372483375081882055215269863 : Int) * 3 * 3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH2)) = N3.frac (1272172681343031110314297378491461929011762158338501248576182719058947372483375081882055215269863) (3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1272172681343031110314297378491461929011762158338501248576182719058947372483375081882055215269863 : Int) * 3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125 = (1272172681343031110314297378491461929011762158338501248576182719058947372483375081882055215269863 : Int) * 3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH2)) = q11EdgeS003G004082P02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P02LogY ^ 2) 1 4 q11EdgeS003G004082P02LogH2 q11EdgeS003G004082P02LogH1 q11EdgeS003G004082P02LogH2_exact hBridge32
theorem q11EdgeS003G004082P02LogH0_exact : hsum (q11EdgeS003G004082P02LogY ^ 2) 0 6 = q11EdgeS003G004082P02LogH0 := by
  have hBridge1 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hInt2 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-27932691643 : Int) * (-27932691643 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 521823122245 * 521823122245 := rfl
  have hBridge6 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02LogY ^ 2) = (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) := pow_two q11EdgeS003G004082P02LogY
  have hBridge8 : (q11EdgeS003G004082P02LogY ^ 2) = N3.frac (780235262422922039449) (272299370909520213840025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P02LogH0 = N3.frac (1038440801327179074603007378671985122803692837185509839750550889330197479302985279144480959265283362240494348974884403612) (1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P02LogH1 = N3.frac (1272172681343031110314297378491461929011762158338501248576182719058947372483375081882055215269863) (3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125) := rfl
  have hInt19 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (780235262422922039449 : Int) * (1272172681343031110314297378491461929011762158338501248576182719058947372483375081882055215269863 : Int) * (1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125 : Int) = (992593985874952255155124226990776509640600994744120119484006060110702299605457972478345657460934119426663186866825487 : Int) * 272299370909520213840025 * 3809954477221425490278074035337368106923642633429136662784730945876586452646849040589945270703125 := rfl
  have hBridge23 : ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH1) = N3.frac (992593985874952255155124226990776509640600994744120119484006060110702299605457972478345657460934119426663186866825487) (1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125 + (992593985874952255155124226990776509640600994744120119484006060110702299605457972478345657460934119426663186866825487 : Int) * 1) * (1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125 : Int) = (1038440801327179074603007378671985122803692837185509839750550889330197479302985279144480959265283362240494348974884403612 : Int) * 1 * 1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH1)) = N3.frac (1038440801327179074603007378671985122803692837185509839750550889330197479302985279144480959265283362240494348974884403612) (1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1038440801327179074603007378671985122803692837185509839750550889330197479302985279144480959265283362240494348974884403612 : Int) * 1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125 = (1038440801327179074603007378671985122803692837185509839750550889330197479302985279144480959265283362240494348974884403612 : Int) * 1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P02LogY ^ 2) * q11EdgeS003G004082P02LogH1)) = q11EdgeS003G004082P02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P02LogY ^ 2) 0 5 q11EdgeS003G004082P02LogH1 q11EdgeS003G004082P02LogH0 q11EdgeS003G004082P02LogH1_exact hBridge32
theorem q11EdgeS003G004082P02LogP0_exact : (q11EdgeS003G004082P02LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P02LogP0 := by
  have hBridge1 : q11EdgeS003G004082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082P02LogP1_exact : (q11EdgeS003G004082P02LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P02LogP1 := by
  have hBridge1 : q11EdgeS003G004082P02LogP1 = N3.frac (780235262422922039449) (272299370909520213840025) := rfl
  have hBridge2 : q11EdgeS003G004082P02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hInt4 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27932691643 : Int) * (-27932691643 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 521823122245 * 521823122245 := rfl
  have hBridge8 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P02LogY ^ 2) = (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) := pow_two q11EdgeS003G004082P02LogY
  have hBridge10 : (q11EdgeS003G004082P02LogY ^ 2) = N3.frac (780235262422922039449) (272299370909520213840025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (780235262422922039449 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 1 * 272299370909520213840025 := rfl
  have hBridge15 : (q11EdgeS003G004082P02LogP0 * (q11EdgeS003G004082P02LogY ^ 2)) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (780235262422922039449 : Int) * 272299370909520213840025 = (780235262422922039449 : Int) * 272299370909520213840025 := rfl
  have hBridge19 : (q11EdgeS003G004082P02LogP0 * (q11EdgeS003G004082P02LogY ^ 2)) = q11EdgeS003G004082P02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P02LogY ^ 2) 0 q11EdgeS003G004082P02LogP0 q11EdgeS003G004082P02LogP1 q11EdgeS003G004082P02LogP0_exact hBridge19
theorem q11EdgeS003G004082P02LogP2_exact : (q11EdgeS003G004082P02LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P02LogP2 := by
  have hBridge1 : q11EdgeS003G004082P02LogP2 = N3.frac (608767064728166020688992752727701512223601) (74146947397720463289035195952104803556292000625) := rfl
  have hBridge2 : q11EdgeS003G004082P02LogP1 = N3.frac (780235262422922039449) (272299370909520213840025) := rfl
  have hBridge3 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hInt4 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27932691643 : Int) * (-27932691643 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 521823122245 * 521823122245 := rfl
  have hBridge8 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P02LogY ^ 2) = (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) := pow_two q11EdgeS003G004082P02LogY
  have hBridge10 : (q11EdgeS003G004082P02LogY ^ 2) = N3.frac (780235262422922039449) (272299370909520213840025) := hBridge9.trans hBridge8
  have hInt11 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (74146947397720463289035195952104803556292000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (780235262422922039449 : Int) * (780235262422922039449 : Int) * (74146947397720463289035195952104803556292000625 : Int) = (608767064728166020688992752727701512223601 : Int) * 272299370909520213840025 * 272299370909520213840025 := rfl
  have hBridge15 : (q11EdgeS003G004082P02LogP1 * (q11EdgeS003G004082P02LogY ^ 2)) = N3.frac (608767064728166020688992752727701512223601) (74146947397720463289035195952104803556292000625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (74146947397720463289035195952104803556292000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (74146947397720463289035195952104803556292000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (608767064728166020688992752727701512223601 : Int) * 74146947397720463289035195952104803556292000625 = (608767064728166020688992752727701512223601 : Int) * 74146947397720463289035195952104803556292000625 := rfl
  have hBridge19 : (q11EdgeS003G004082P02LogP1 * (q11EdgeS003G004082P02LogY ^ 2)) = q11EdgeS003G004082P02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P02LogY ^ 2) 1 q11EdgeS003G004082P02LogP1 q11EdgeS003G004082P02LogP2 q11EdgeS003G004082P02LogP1_exact hBridge19
theorem q11EdgeS003G004082P02LogP3_exact : (q11EdgeS003G004082P02LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P02LogP3 := by
  have hBridge1 : q11EdgeS003G004082P02LogP3 = N3.frac (474981530502612582495991047203850947176757610126188737830835849) (20190167131260569042472212738456792343578960514735801756020320950015625) := rfl
  have hBridge2 : q11EdgeS003G004082P02LogP2 = N3.frac (608767064728166020688992752727701512223601) (74146947397720463289035195952104803556292000625) := rfl
  have hBridge3 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hInt4 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27932691643 : Int) * (-27932691643 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 521823122245 * 521823122245 := rfl
  have hBridge8 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P02LogY ^ 2) = (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) := pow_two q11EdgeS003G004082P02LogY
  have hBridge10 : (q11EdgeS003G004082P02LogY ^ 2) = N3.frac (780235262422922039449) (272299370909520213840025) := hBridge9.trans hBridge8
  have hInt11 : (74146947397720463289035195952104803556292000625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20190167131260569042472212738456792343578960514735801756020320950015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (608767064728166020688992752727701512223601 : Int) * (780235262422922039449 : Int) * (20190167131260569042472212738456792343578960514735801756020320950015625 : Int) = (474981530502612582495991047203850947176757610126188737830835849 : Int) * 74146947397720463289035195952104803556292000625 * 272299370909520213840025 := rfl
  have hBridge15 : (q11EdgeS003G004082P02LogP2 * (q11EdgeS003G004082P02LogY ^ 2)) = N3.frac (474981530502612582495991047203850947176757610126188737830835849) (20190167131260569042472212738456792343578960514735801756020320950015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20190167131260569042472212738456792343578960514735801756020320950015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20190167131260569042472212738456792343578960514735801756020320950015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (474981530502612582495991047203850947176757610126188737830835849 : Int) * 20190167131260569042472212738456792343578960514735801756020320950015625 = (474981530502612582495991047203850947176757610126188737830835849 : Int) * 20190167131260569042472212738456792343578960514735801756020320950015625 := rfl
  have hBridge19 : (q11EdgeS003G004082P02LogP2 * (q11EdgeS003G004082P02LogY ^ 2)) = q11EdgeS003G004082P02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P02LogY ^ 2) 2 q11EdgeS003G004082P02LogP2 q11EdgeS003G004082P02LogP3 q11EdgeS003G004082P02LogP2_exact hBridge19
theorem q11EdgeS003G004082P02LogP4_exact : (q11EdgeS003G004082P02LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P02LogP4 := by
  have hBridge1 : q11EdgeS003G004082P02LogP4 = N3.frac (370597339097747077569028504076684303729303505673905420088590475572419715619421407201) (5497769808400325382796643629635451813742630062668306872705239460139374390543793709365000390625) := rfl
  have hBridge2 : q11EdgeS003G004082P02LogP3 = N3.frac (474981530502612582495991047203850947176757610126188737830835849) (20190167131260569042472212738456792343578960514735801756020320950015625) := rfl
  have hBridge3 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hInt4 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27932691643 : Int) * (-27932691643 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 521823122245 * 521823122245 := rfl
  have hBridge8 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P02LogY ^ 2) = (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) := pow_two q11EdgeS003G004082P02LogY
  have hBridge10 : (q11EdgeS003G004082P02LogY ^ 2) = N3.frac (780235262422922039449) (272299370909520213840025) := hBridge9.trans hBridge8
  have hInt11 : (20190167131260569042472212738456792343578960514735801756020320950015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5497769808400325382796643629635451813742630062668306872705239460139374390543793709365000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (474981530502612582495991047203850947176757610126188737830835849 : Int) * (780235262422922039449 : Int) * (5497769808400325382796643629635451813742630062668306872705239460139374390543793709365000390625 : Int) = (370597339097747077569028504076684303729303505673905420088590475572419715619421407201 : Int) * 20190167131260569042472212738456792343578960514735801756020320950015625 * 272299370909520213840025 := rfl
  have hBridge15 : (q11EdgeS003G004082P02LogP3 * (q11EdgeS003G004082P02LogY ^ 2)) = N3.frac (370597339097747077569028504076684303729303505673905420088590475572419715619421407201) (5497769808400325382796643629635451813742630062668306872705239460139374390543793709365000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5497769808400325382796643629635451813742630062668306872705239460139374390543793709365000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5497769808400325382796643629635451813742630062668306872705239460139374390543793709365000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (370597339097747077569028504076684303729303505673905420088590475572419715619421407201 : Int) * 5497769808400325382796643629635451813742630062668306872705239460139374390543793709365000390625 = (370597339097747077569028504076684303729303505673905420088590475572419715619421407201 : Int) * 5497769808400325382796643629635451813742630062668306872705239460139374390543793709365000390625 := rfl
  have hBridge19 : (q11EdgeS003G004082P02LogP3 * (q11EdgeS003G004082P02LogY ^ 2)) = q11EdgeS003G004082P02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P02LogY ^ 2) 3 q11EdgeS003G004082P02LogP3 q11EdgeS003G004082P02LogP4 q11EdgeS003G004082P02LogP3_exact hBridge19
theorem q11EdgeS003G004082P02LogP5_exact : (q11EdgeS003G004082P02LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P02LogP5 := by
  have hBridge1 : q11EdgeS003G004082P02LogP5 = N3.frac (289153112124167317142397097570412981833245634249921677049954876323553274975129315761463223508816414672249) (1497039260232762081310032113196240037942355319178594112021741534300269519485396567347767119203206966985667656259765625) := rfl
  have hBridge2 : q11EdgeS003G004082P02LogP4 = N3.frac (370597339097747077569028504076684303729303505673905420088590475572419715619421407201) (5497769808400325382796643629635451813742630062668306872705239460139374390543793709365000390625) := rfl
  have hBridge3 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hInt4 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27932691643 : Int) * (-27932691643 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 521823122245 * 521823122245 := rfl
  have hBridge8 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P02LogY ^ 2) = (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) := pow_two q11EdgeS003G004082P02LogY
  have hBridge10 : (q11EdgeS003G004082P02LogY ^ 2) = N3.frac (780235262422922039449) (272299370909520213840025) := hBridge9.trans hBridge8
  have hInt11 : (5497769808400325382796643629635451813742630062668306872705239460139374390543793709365000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1497039260232762081310032113196240037942355319178594112021741534300269519485396567347767119203206966985667656259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (370597339097747077569028504076684303729303505673905420088590475572419715619421407201 : Int) * (780235262422922039449 : Int) * (1497039260232762081310032113196240037942355319178594112021741534300269519485396567347767119203206966985667656259765625 : Int) = (289153112124167317142397097570412981833245634249921677049954876323553274975129315761463223508816414672249 : Int) * 5497769808400325382796643629635451813742630062668306872705239460139374390543793709365000390625 * 272299370909520213840025 := rfl
  have hBridge15 : (q11EdgeS003G004082P02LogP4 * (q11EdgeS003G004082P02LogY ^ 2)) = N3.frac (289153112124167317142397097570412981833245634249921677049954876323553274975129315761463223508816414672249) (1497039260232762081310032113196240037942355319178594112021741534300269519485396567347767119203206966985667656259765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1497039260232762081310032113196240037942355319178594112021741534300269519485396567347767119203206966985667656259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1497039260232762081310032113196240037942355319178594112021741534300269519485396567347767119203206966985667656259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (289153112124167317142397097570412981833245634249921677049954876323553274975129315761463223508816414672249 : Int) * 1497039260232762081310032113196240037942355319178594112021741534300269519485396567347767119203206966985667656259765625 = (289153112124167317142397097570412981833245634249921677049954876323553274975129315761463223508816414672249 : Int) * 1497039260232762081310032113196240037942355319178594112021741534300269519485396567347767119203206966985667656259765625 := rfl
  have hBridge19 : (q11EdgeS003G004082P02LogP4 * (q11EdgeS003G004082P02LogY ^ 2)) = q11EdgeS003G004082P02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P02LogY ^ 2) 4 q11EdgeS003G004082P02LogP4 q11EdgeS003G004082P02LogP5 q11EdgeS003G004082P02LogP4_exact hBridge19
theorem q11EdgeS003G004082P02LogP6_exact : (q11EdgeS003G004082P02LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P02LogP6 := by
  have hBridge1 : q11EdgeS003G004082P02LogP6 = N3.frac (225607454318604287115013501017664095577960948907445443640503331042966440419357779413910772672111861498461202569553633983550801) (407642848788234636194425121451554542684023525724610723682754574892355520844867581159308996895078405908213367033473083145884537529687744140625) := rfl
  have hBridge2 : q11EdgeS003G004082P02LogP5 = N3.frac (289153112124167317142397097570412981833245634249921677049954876323553274975129315761463223508816414672249) (1497039260232762081310032113196240037942355319178594112021741534300269519485396567347767119203206966985667656259765625) := rfl
  have hBridge3 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hInt4 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-27932691643 : Int) * (-27932691643 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 521823122245 * 521823122245 := rfl
  have hBridge8 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P02LogY ^ 2) = (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) := pow_two q11EdgeS003G004082P02LogY
  have hBridge10 : (q11EdgeS003G004082P02LogY ^ 2) = N3.frac (780235262422922039449) (272299370909520213840025) := hBridge9.trans hBridge8
  have hInt11 : (1497039260232762081310032113196240037942355319178594112021741534300269519485396567347767119203206966985667656259765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (407642848788234636194425121451554542684023525724610723682754574892355520844867581159308996895078405908213367033473083145884537529687744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (289153112124167317142397097570412981833245634249921677049954876323553274975129315761463223508816414672249 : Int) * (780235262422922039449 : Int) * (407642848788234636194425121451554542684023525724610723682754574892355520844867581159308996895078405908213367033473083145884537529687744140625 : Int) = (225607454318604287115013501017664095577960948907445443640503331042966440419357779413910772672111861498461202569553633983550801 : Int) * 1497039260232762081310032113196240037942355319178594112021741534300269519485396567347767119203206966985667656259765625 * 272299370909520213840025 := rfl
  have hBridge15 : (q11EdgeS003G004082P02LogP5 * (q11EdgeS003G004082P02LogY ^ 2)) = N3.frac (225607454318604287115013501017664095577960948907445443640503331042966440419357779413910772672111861498461202569553633983550801) (407642848788234636194425121451554542684023525724610723682754574892355520844867581159308996895078405908213367033473083145884537529687744140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (407642848788234636194425121451554542684023525724610723682754574892355520844867581159308996895078405908213367033473083145884537529687744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (407642848788234636194425121451554542684023525724610723682754574892355520844867581159308996895078405908213367033473083145884537529687744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (225607454318604287115013501017664095577960948907445443640503331042966440419357779413910772672111861498461202569553633983550801 : Int) * 407642848788234636194425121451554542684023525724610723682754574892355520844867581159308996895078405908213367033473083145884537529687744140625 = (225607454318604287115013501017664095577960948907445443640503331042966440419357779413910772672111861498461202569553633983550801 : Int) * 407642848788234636194425121451554542684023525724610723682754574892355520844867581159308996895078405908213367033473083145884537529687744140625 := rfl
  have hBridge19 : (q11EdgeS003G004082P02LogP5 * (q11EdgeS003G004082P02LogY ^ 2)) = q11EdgeS003G004082P02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P02LogY ^ 2) 5 q11EdgeS003G004082P02LogP5 q11EdgeS003G004082P02LogP6 q11EdgeS003G004082P02LogP5_exact hBridge19
def q11EdgeS003G004082P02LogPositive : QI := ⟨((1406422539813 : Rat) / 1099511627776), ((1406422539815 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082P02LogPositive_exact : logPos q11EdgeS003G004082P02LogArgument q11EdgeS003G004082P02LogK = q11EdgeS003G004082P02LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082P02LogArgument q11EdgeS003G004082P02LogK q11EdgeS003G004082P02LogDown q11EdgeS003G004082P02LogUp q11EdgeS003G004082P02LogY q11EdgeS003G004082P02LogH0 q11EdgeS003G004082P02LogP6 q11EdgeS003G004082P02LogPositive
    q11EdgeS003G004082P02LogDown_exact q11EdgeS003G004082P02LogUp_exact q11EdgeS003G004082P02LogY_exact q11EdgeS003G004082P02LogH0_exact q11EdgeS003G004082P02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P02LogDown = N3.frac (246945215301) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G004082P02LogUp = N3.frac (987780861205) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G004082P02LogY = N3.frac (-27932691643) (521823122245) := rfl
  have hBridge7 : q11EdgeS003G004082P02LogH0 = N3.frac (1038440801327179074603007378671985122803692837185509839750550889330197479302985279144480959265283362240494348974884403612) (1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125) := rfl
  have hBridge8 : q11EdgeS003G004082P02LogP6 = N3.frac (225607454318604287115013501017664095577960948907445443640503331042966440419357779413910772672111861498461202569553633983550801) (407642848788234636194425121451554542684023525724610723682754574892355520844867581159308996895078405908213367033473083145884537529687744140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (246945215301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 246945215300 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082P02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (521823122245 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 521823122244 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-27932691643 : Int) * 1 < (0 : Int) * 521823122245 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 27932691642 rfl
  have hBridge16 : q11EdgeS003G004082P02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G004082P02LogY) = N3.frac (27932691643) (521823122245) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-27932691643) (521823122245))
  have hInt18 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (541364462722317447473645743384449129394535082762189553255197610528417637587992723201604159012134223397672628660879945826130712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-27932691643 : Int) * (1038440801327179074603007378671985122803692837185509839750550889330197479302985279144480959265283362240494348974884403612 : Int) * (541364462722317447473645743384449129394535082762189553255197610528417637587992723201604159012134223397672628660879945826130712890625 : Int) = (-29006446692981918245927897748898295277959039642790650341494482031039824997666162371711065480442003992481998257799479197663951414516 : Int) * 521823122245 * 1037448207341304122347852254444994346294052236190765719631066883270086777003379821172002613607822428121067685788017578125 := rfl
  have hBridge22 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogH0) = N3.frac (-29006446692981918245927897748898295277959039642790650341494482031039824997666162371711065480442003992481998257799479197663951414516) (541364462722317447473645743384449129394535082762189553255197610528417637587992723201604159012134223397672628660879945826130712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (541364462722317447473645743384449129394535082762189553255197610528417637587992723201604159012134223397672628660879945826130712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (541364462722317447473645743384449129394535082762189553255197610528417637587992723201604159012134223397672628660879945826130712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-29006446692981918245927897748898295277959039642790650341494482031039824997666162371711065480442003992481998257799479197663951414516 : Int) * (541364462722317447473645743384449129394535082762189553255197610528417637587992723201604159012134223397672628660879945826130712890625 : Int) = (-58012893385963836491855795497796590555918079285581300682988964062079649995332324743422130960884007984963996515598958395327902829032 : Int) * 1 * 541364462722317447473645743384449129394535082762189553255197610528417637587992723201604159012134223397672628660879945826130712890625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogH0)) = N3.frac (-58012893385963836491855795497796590555918079285581300682988964062079649995332324743422130960884007984963996515598958395327902829032) (541364462722317447473645743384449129394535082762189553255197610528417637587992723201604159012134223397672628660879945826130712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (407642848788234636194425121451554542684023525724610723682754574892355520844867581159308996895078405908213367033473083145884537529687744140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (212717464115523012680626601738713517972290278672649443869343957132386642669831981484131557506508824445101354075051077673351956196009538027371641845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27932691643 : Int) * (225607454318604287115013501017664095577960948907445443640503331042966440419357779413910772672111861498461202569553633983550801 : Int) * (212717464115523012680626601738713517972290278672649443869343957132386642669831981484131557506508824445101354075051077673351956196009538027371641845703125 : Int) = (6301823453843782230121510199708277877931663052527351324055514891337531164231252460461982877765971772839240690374300918212610258558656043 : Int) * 521823122245 * 407642848788234636194425121451554542684023525724610723682754574892355520844867581159308996895078405908213367033473083145884537529687744140625 := rfl
  have hBridge32 : ((-q11EdgeS003G004082P02LogY) * q11EdgeS003G004082P02LogP6) = N3.frac (6301823453843782230121510199708277877931663052527351324055514891337531164231252460461982877765971772839240690374300918212610258558656043) (212717464115523012680626601738713517972290278672649443869343957132386642669831981484131557506508824445101354075051077673351956196009538027371641845703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (521823122245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-27932691643 : Int) * (-27932691643 : Int) * (272299370909520213840025 : Int) = (780235262422922039449 : Int) * 521823122245 * 521823122245 := rfl
  have hBridge37 : (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) = N3.frac (780235262422922039449) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G004082P02LogY ^ 2) = (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogY) := pow_two q11EdgeS003G004082P02LogY
  have hBridge39 : (q11EdgeS003G004082P02LogY ^ 2) = N3.frac (780235262422922039449) (272299370909520213840025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 272299370909520213840025 - (780235262422922039449 : Int) * 1) * (272299370909520213840025 : Int) = (271519135647097291800576 : Int) * 1 * 272299370909520213840025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G004082P02LogY ^ 2)) = N3.frac (271519135647097291800576) (272299370909520213840025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (212717464115523012680626601738713517972290278672649443869343957132386642669831981484131557506508824445101354075051077673351956196009538027371641845703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (272299370909520213840025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (212107952364240773792406535571126359785175840134204886984012503639399883269957409287449258020913274692302419107502847000977495734667264707788800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (271519135647097291800576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6301823453843782230121510199708277877931663052527351324055514891337531164231252460461982877765971772839240690374300918212610258558656043 : Int) * 272299370909520213840025 * (212107952364240773792406535571126359785175840134204886984012503639399883269957409287449258020913274692302419107502847000977495734667264707788800000000000 : Int) = (6301823453843782230121510199708277877931663052527351324055514891337531164231252460461982877765971772839240690374300918212610258558656043 : Int) * 212717464115523012680626601738713517972290278672649443869343957132386642669831981484131557506508824445101354075051077673351956196009538027371641845703125 * (271519135647097291800576 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G004082P02LogY) * q11EdgeS003G004082P02LogP6) / ((1 : Rat) - (q11EdgeS003G004082P02LogY ^ 2))) = N3.frac (6301823453843782230121510199708277877931663052527351324055514891337531164231252460461982877765971772839240690374300918212610258558656043) (212107952364240773792406535571126359785175840134204886984012503639399883269957409287449258020913274692302419107502847000977495734667264707788800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (212107952364240773792406535571126359785175840134204886984012503639399883269957409287449258020913274692302419107502847000977495734667264707788800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (106053976182120386896203267785563179892587920067102443492006251819699941634978704643724629010456637346151209553751423500488747867333632353894400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6301823453843782230121510199708277877931663052527351324055514891337531164231252460461982877765971772839240690374300918212610258558656043 : Int) * (106053976182120386896203267785563179892587920067102443492006251819699941634978704643724629010456637346151209553751423500488747867333632353894400000000000 : Int) = (6301823453843782230121510199708277877931663052527351324055514891337531164231252460461982877765971772839240690374300918212610258558656043 : Int) * 1 * 212107952364240773792406535571126359785175840134204886984012503639399883269957409287449258020913274692302419107502847000977495734667264707788800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G004082P02LogY) * q11EdgeS003G004082P02LogP6) / ((1 : Rat) - (q11EdgeS003G004082P02LogY ^ 2)))) = N3.frac (6301823453843782230121510199708277877931663052527351324055514891337531164231252460461982877765971772839240690374300918212610258558656043) (106053976182120386896203267785563179892587920067102443492006251819699941634978704643724629010456637346151209553751423500488747867333632353894400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G004082P02LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G004082P02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G004082P02LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G004082P02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((987780861205 : Int) * 274877906944 - (246945215301 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G004082P02LogUp - q11EdgeS003G004082P02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (987780861204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (246945215301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (987780861204 : Int) = (1 : Int) * 1099511627776 * (246945215301 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G004082P02LogUp - q11EdgeS003G004082P02LogDown) / q11EdgeS003G004082P02LogDown) = N3.frac (1) (987780861204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (541364462722317447473645743384449129394535082762189553255197610528417637587992723201604159012134223397672628660879945826130712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (106053976182120386896203267785563179892587920067102443492006251819699941634978704643724629010456637346151209553751423500488747867333632353894400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (4899693699613961874604590971693018911037561907100132889330688834070137303536016154540077860283096645392185881383315765722580151470813814749921280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-58012893385963836491855795497796590555918079285581300682988964062079649995332324743422130960884007984963996515598958395327902829032 : Int) * 106053976182120386896203267785563179892587920067102443492006251819699941634978704643724629010456637346151209553751423500488747867333632353894400000000000 - (6301823453843782230121510199708277877931663052527351324055514891337531164231252460461982877765971772839240690374300918212610258558656043 : Int) * 541364462722317447473645743384449129394535082762189553255197610528417637587992723201604159012134223397672628660879945826130712890625) * (4899693699613961874604590971693018911037561907100132889330688834070137303536016154540077860283096645392185881383315765722580151470813814749921280000000000 : Int) = (-525053688951470565315005777299633627156109945612345598380753693798101060394389882562081847457858570391465679070952226664535959026481295455789761662146601 : Int) * 541364462722317447473645743384449129394535082762189553255197610528417637587992723201604159012134223397672628660879945826130712890625 * 106053976182120386896203267785563179892587920067102443492006251819699941634978704643724629010456637346151209553751423500488747867333632353894400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P02LogY) * q11EdgeS003G004082P02LogP6) / ((1 : Rat) - (q11EdgeS003G004082P02LogY ^ 2))))) = N3.frac (-525053688951470565315005777299633627156109945612345598380753693798101060394389882562081847457858570391465679070952226664535959026481295455789761662146601) (4899693699613961874604590971693018911037561907100132889330688834070137303536016154540077860283096645392185881383315765722580151470813814749921280000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G004082P02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (4899693699613961874604590971693018911037561907100132889330688834070137303536016154540077860283096645392185881383315765722580151470813814749921280000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (239242856426462982158427293539698189015505952495123676236850040726080923024219538795902239271635578388290326239419715123172858958535830798336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-525053688951470565315005777299633627156109945612345598380753693798101060394389882562081847457858570391465679070952226664535959026481295455789761662146601 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 4899693699613961874604590971693018911037561907100132889330688834070137303536016154540077860283096645392185881383315765722580151470813814749921280000000000) * (239242856426462982158427293539698189015505952495123676236850040726080923024219538795902239271635578388290326239419715123172858958535830798336000000000000000000000 : Int) = (306023635646387693753032059937633605123796298794479129810050656817601937616088739119238950777752689748907289501975191346976437619303830641597952028111317295507099 : Int) * 4899693699613961874604590971693018911037561907100132889330688834070137303536016154540077860283096645392185881383315765722580151470813814749921280000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P02LogY) * q11EdgeS003G004082P02LogP6) / ((1 : Rat) - (q11EdgeS003G004082P02LogY ^ 2))))) + ((q11EdgeS003G004082P02LogK : Rat) * L2.lo)) = N3.frac (306023635646387693753032059937633605123796298794479129810050656817601937616088739119238950777752689748907289501975191346976437619303830641597952028111317295507099) (239242856426462982158427293539698189015505952495123676236850040726080923024219538795902239271635578388290326239419715123172858958535830798336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (541364462722317447473645743384449129394535082762189553255197610528417637587992723201604159012134223397672628660879945826130712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (106053976182120386896203267785563179892587920067102443492006251819699941634978704643724629010456637346151209553751423500488747867333632353894400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (24498468498069809373022954858465094555187809535500664446653444170350686517680080772700389301415483226960929406916578828612900757354069073749606400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-58012893385963836491855795497796590555918079285581300682988964062079649995332324743422130960884007984963996515598958395327902829032 : Int) * 106053976182120386896203267785563179892587920067102443492006251819699941634978704643724629010456637346151209553751423500488747867333632353894400000000000 + (6301823453843782230121510199708277877931663052527351324055514891337531164231252460461982877765971772839240690374300918212610258558656043 : Int) * 541364462722317447473645743384449129394535082762189553255197610528417637587992723201604159012134223397672628660879945826130712890625) * (24498468498069809373022954858465094555187809535500664446653444170350686517680080772700389301415483226960929406916578828612900757354069073749606400000000000 : Int) = (-2625268444757349915132593210670777819642837462837348387475438201354193588324069614871011362450656118521238867475802081593480842205382263053009354211641139 : Int) * 541364462722317447473645743384449129394535082762189553255197610528417637587992723201604159012134223397672628660879945826130712890625 * 106053976182120386896203267785563179892587920067102443492006251819699941634978704643724629010456637346151209553751423500488747867333632353894400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P02LogY) * q11EdgeS003G004082P02LogP6) / ((1 : Rat) - (q11EdgeS003G004082P02LogY ^ 2))))) = N3.frac (-2625268444757349915132593210670777819642837462837348387475438201354193588324069614871011362450656118521238867475802081593480842205382263053009354211641139) (24498468498069809373022954858465094555187809535500664446653444170350686517680080772700389301415483226960929406916578828612900757354069073749606400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (24498468498069809373022954858465094555187809535500664446653444170350686517680080772700389301415483226960929406916578828612900757354069073749606400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (987780861204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (24498468498069809373022954858465094555187809535500664446653444170350686517680080772700389301415483226960929406916578828612900757354069073749606400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2625268444757349915132593210670777819642837462837348387475438201354193588324069614871011362450656118521238867475802081593480842205382263053009354211641139 : Int) * 987780861204 + (1 : Int) * 24498468498069809373022954858465094555187809535500664446653444170350686517680080772700389301415483226960929406916578828612900757354069073749606400000000000) * (24498468498069809373022954858465094555187809535500664446653444170350686517680080772700389301415483226960929406916578828612900757354069073749606400000000000 : Int) = (-2625268444732548393398097588630996419219095410936279582551830121603965064812209358528931265720662835559162065804811554205610638025057109836087754211641139 : Int) * 24498468498069809373022954858465094555187809535500664446653444170350686517680080772700389301415483226960929406916578828612900757354069073749606400000000000 * 987780861204 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P02LogY) * q11EdgeS003G004082P02LogP6) / ((1 : Rat) - (q11EdgeS003G004082P02LogY ^ 2))))) + ((q11EdgeS003G004082P02LogUp - q11EdgeS003G004082P02LogDown) / q11EdgeS003G004082P02LogDown)) = N3.frac (-2625268444732548393398097588630996419219095410936279582551830121603965064812209358528931265720662835559162065804811554205610638025057109836087754211641139) (24498468498069809373022954858465094555187809535500664446653444170350686517680080772700389301415483226960929406916578828612900757354069073749606400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G004082P02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (24498468498069809373022954858465094555187809535500664446653444170350686517680080772700389301415483226960929406916578828612900757354069073749606400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (239242856426462982158427293539698189015505952495123676236850040726080923024219538795902239271635578388290326239419715123172858958535830798336000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2625268444732548393398097588630996419219095410936279582551830121603965064812209358528931265720662835559162065804811554205610638025057109836087754211641139 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 24498468498069809373022954858465094555187809535500664446653444170350686517680080772700389301415483226960929406916578828612900757354069073749606400000000000) * (239242856426462982158427293539698189015505952495123676236850040726080923024219538795902239271635578388290326239419715123172858958535830798336000000000000000000000 : Int) = (306023635646629924546254015356220629882658605697236733310659191646288866972075525668283670939901031330387437042529688862318146759159128738278487727464832961010021 : Int) * 24498468498069809373022954858465094555187809535500664446653444170350686517680080772700389301415483226960929406916578828612900757354069073749606400000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P02LogY) * q11EdgeS003G004082P02LogP6) / ((1 : Rat) - (q11EdgeS003G004082P02LogY ^ 2))))) + ((q11EdgeS003G004082P02LogUp - q11EdgeS003G004082P02LogDown) / q11EdgeS003G004082P02LogDown)) + ((q11EdgeS003G004082P02LogK : Rat) * L2.hi)) = N3.frac (306023635646629924546254015356220629882658605697236733310659191646288866972075525668283670939901031330387437042529688862318146759159128738278487727464832961010021) (239242856426462982158427293539698189015505952495123676236850040726080923024219538795902239271635578388290326239419715123172858958535830798336000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (239242856426462982158427293539698189015505952495123676236850040726080923024219538795902239271635578388290326239419715123172858958535830798336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1406422539813 : Int) * 239242856426462982158427293539698189015505952495123676236850040726080923024219538795902239271635578388290326239419715123172858958535830798336000000000000000000000 ≤ (306023635646387693753032059937633605123796298794479129810050656817601937616088739119238950777752689748907289501975191346976437619303830641597952028111317295507099 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66294661289447835739908274480062732750249268928654941752239967587141850025512134681459745550828869165786142245434515226083821495846158025466990510632432853581824 rfl
  have hInt115 : (306023635646387693753032059937633605123796298794479129810050656817601937616088739119238950777752689748907289501975191346976437619303830641597952028111317295507099 : Int) * 1099511627776 < ((1406422539813 : Int)+1) * 239242856426462982158427293539698189015505952495123676236850040726080923024219538795902239271635578388290326239419715123172858958535830798336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172948195137015146418519019059635456265256683566468734484610073138939072998707404114442493720806709222504183993985199897089037462689672772869009489367567146418175 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P02LogY) * q11EdgeS003G004082P02LogP6) / ((1 : Rat) - (q11EdgeS003G004082P02LogY ^ 2))))) + ((q11EdgeS003G004082P02LogK : Rat) * L2.lo))) = N3.frac (1406422539813) 1099511627776 := root129_rdn_cert (1406422539813 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (239242856426462982158427293539698189015505952495123676236850040726080923024219538795902239271635578388290326239419715123172858958535830798336000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1406422539815 : Int)-1) * 239242856426462982158427293539698189015505952495123676236850040726080923024219538795902239271635578388290326239419715123172858958535830798336000000000000000000000 < (306023635646629924546254015356220629882658605697236733310659191646288866972075525668283670939901031330387437042529688862318146759159128738278487727464832961010021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93387378615928723533804019469873488236236884548417201563344923757211976288914519187687219711296448521214352737124949331146609916240756278993550756066130757943295 rfl
  have hInt119 : (306023635646629924546254015356220629882658605697236733310659191646288866972075525668283670939901031330387437042529688862318146759159128738278487727464832961010021 : Int) * 1099511627776 ≤ (1406422539815 : Int) * 239242856426462982158427293539698189015505952495123676236850040726080923024219538795902239271635578388290326239419715123172858958535830798336000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145855477810534258624623274069824700779269067946706474673505116968868946735305019608215019560339129867075973502294765792026249042295074519342449243933869242056704 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P02LogY) * q11EdgeS003G004082P02LogP6) / ((1 : Rat) - (q11EdgeS003G004082P02LogY ^ 2))))) + ((q11EdgeS003G004082P02LogUp - q11EdgeS003G004082P02LogDown) / q11EdgeS003G004082P02LogDown)) + ((q11EdgeS003G004082P02LogK : Rat) * L2.hi))) = N3.frac (1406422539815) 1099511627776 := root129_rup_cert (1406422539815 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G004082P02LogPositive.lo = N3.frac (1406422539813) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G004082P02LogPositive.hi = N3.frac (1406422539815) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1406422539813 : Int) * 1099511627776 = (1406422539813 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P02LogY) * q11EdgeS003G004082P02LogP6) / ((1 : Rat) - (q11EdgeS003G004082P02LogY ^ 2))))) + ((q11EdgeS003G004082P02LogK : Rat) * L2.lo))) = q11EdgeS003G004082P02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1406422539815 : Int) * 1099511627776 = (1406422539815 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G004082P02LogY * q11EdgeS003G004082P02LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P02LogY) * q11EdgeS003G004082P02LogP6) / ((1 : Rat) - (q11EdgeS003G004082P02LogY ^ 2))))) + ((q11EdgeS003G004082P02LogUp - q11EdgeS003G004082P02LogDown) / q11EdgeS003G004082P02LogDown)) + ((q11EdgeS003G004082P02LogK : Rat) * L2.hi))) = q11EdgeS003G004082P02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G004082P02LogValue : QI := ⟨((1406422539813 : Rat) / 1099511627776), ((1406422539815 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G004082P02LogValue_exact : logI q11EdgeS003G004082P02LogArgument = q11EdgeS003G004082P02LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082P02LogArgument q11EdgeS003G004082P02LogK q11EdgeS003G004082P02LogPositive q11EdgeS003G004082P02LogValue q11EdgeS003G004082P02LogK_exact q11EdgeS003G004082P02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P02LogArgument = N3.frac (5718379894088235318657751412914232584455481) (1591300619533030512853638941169162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt7 : (0 : Int) * 1591300619533030512853638941169162025000000 < (5718379894088235318657751412914232584455481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5718379894088235318657751412914232584455480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082P02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P02LogPositive.lo = N3.frac (1406422539813) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G004082P02LogPositive.hi = N3.frac (1406422539815) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G004082P02LogValue.lo = N3.frac (1406422539813) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G004082P02LogValue.hi = N3.frac (1406422539815) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1406422539813 : Int) * 1099511627776 = (1406422539813 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G004082P02LogPositive.lo = q11EdgeS003G004082P02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1406422539815 : Int) * 1099511627776 = (1406422539815 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G004082P02LogPositive.hi = q11EdgeS003G004082P02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082P02AtanMagnitude : Rat := ((2375543737182037385941 : Rat) / 274174847175000000000)
def q11EdgeS003G004082P02AtanReduced : Rat := ((274174847175000000000 : Rat) / 2375543737182037385941)
def q11EdgeS003G004082P02AtanRatio : Rat := ((274174847175000000000 : Rat) / 2375543737182037385941)
def q11EdgeS003G004082P02AtanDown : Rat := ((63450406699 : Rat) / 549755813888)
def q11EdgeS003G004082P02AtanUp : Rat := ((126900813399 : Rat) / 1099511627776)
def q11EdgeS003G004082P02AtanIndex : Nat := 0
theorem q11EdgeS003G004082P02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082P02AtanArgument = q11EdgeS003G004082P02AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082P02AtanArgument = N3.frac (2375543737182037385941) (274174847175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (0 : Int) * 274174847175000000000 ≤ (2375543737182037385941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2375543737182037385941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082P02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082P02AtanMagnitude = N3.frac (2375543737182037385941) (274174847175000000000) := rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2375543737182037385941 : Int) * 274174847175000000000 = (2375543737182037385941 : Int) * 274174847175000000000 := rfl
  have hBridge11 : q11EdgeS003G004082P02AtanArgument = q11EdgeS003G004082P02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082P02AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082P02AtanMagnitude = q11EdgeS003G004082P02AtanReduced := by
  have hBridge1 : q11EdgeS003G004082P02AtanMagnitude = N3.frac (2375543737182037385941) (274174847175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (1 : Int) * 274174847175000000000 < (2375543737182037385941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2101368890007037385940 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082P02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2375543737182037385941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2375543737182037385941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 274174847175000000000 * (2375543737182037385941 : Int) = (274174847175000000000 : Int) * 1 * (2375543737182037385941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082P02AtanMagnitude) = N3.frac (274174847175000000000) (2375543737182037385941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082P02AtanReduced = N3.frac (274174847175000000000) (2375543737182037385941) := rfl
  have hInt14 : (2375543737182037385941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2375543737182037385941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (274174847175000000000 : Int) * 2375543737182037385941 = (274174847175000000000 : Int) * 2375543737182037385941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082P02AtanMagnitude) = q11EdgeS003G004082P02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082P02AtanIndex_exact : atIdx q11EdgeS003G004082P02AtanReduced = q11EdgeS003G004082P02AtanIndex := by
  have hBridge1 : q11EdgeS003G004082P02AtanReduced = N3.frac (274174847175000000000) (2375543737182037385941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2375543737182037385941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2375543737182037385940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (274174847175000000000 : Int) * 8 < (1 : Int) * 2375543737182037385941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 182144959782037385940 rfl
  have hBridge13 : q11EdgeS003G004082P02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G004082P02AtanIndex]
theorem q11EdgeS003G004082P02AtanRatio_exact : (q11EdgeS003G004082P02AtanReduced - (q11EdgeS003G004082P02AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082P02AtanReduced * ((q11EdgeS003G004082P02AtanIndex : Rat) / 4)) = q11EdgeS003G004082P02AtanRatio := by
  have hBridge1 : q11EdgeS003G004082P02AtanReduced = N3.frac (274174847175000000000) (2375543737182037385941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G004082P02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G004082P02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G004082P02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082P02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2375543737182037385941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2375543737182037385941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((274174847175000000000 : Int) * 1 - (0 : Int) * 2375543737182037385941) * (2375543737182037385941 : Int) = (274174847175000000000 : Int) * 2375543737182037385941 * 1 := rfl
  have hBridge16 : (q11EdgeS003G004082P02AtanReduced - ((q11EdgeS003G004082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (274174847175000000000) (2375543737182037385941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2375543737182037385941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (274174847175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2375543737182037385941 * 1 := rfl
  have hBridge22 : (q11EdgeS003G004082P02AtanReduced * ((q11EdgeS003G004082P02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082P02AtanReduced * ((q11EdgeS003G004082P02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2375543737182037385941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2375543737182037385941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274174847175000000000 : Int) * 1 * (2375543737182037385941 : Int) = (274174847175000000000 : Int) * 2375543737182037385941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082P02AtanReduced - ((q11EdgeS003G004082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P02AtanReduced * ((q11EdgeS003G004082P02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (274174847175000000000) (2375543737182037385941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082P02AtanRatio = N3.frac (274174847175000000000) (2375543737182037385941) := rfl
  have hInt35 : (2375543737182037385941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2375543737182037385941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (274174847175000000000 : Int) * 2375543737182037385941 = (274174847175000000000 : Int) * 2375543737182037385941 := rfl
  have hBridge38 : ((q11EdgeS003G004082P02AtanReduced - ((q11EdgeS003G004082P02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P02AtanReduced * ((q11EdgeS003G004082P02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082P02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082P02AtanDown_exact : rdn q11EdgeS003G004082P02AtanRatio = q11EdgeS003G004082P02AtanDown := by
  have hBridge1 : q11EdgeS003G004082P02AtanRatio = N3.frac (274174847175000000000) (2375543737182037385941) := rfl
  have hInt2 : 0 < (2375543737182037385941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (126900813398 : Int) * 2375543737182037385941 ≤ (274174847175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1695004462041450362482 rfl
  have hInt4 : (274174847175000000000 : Int) * 1099511627776 < ((126900813398 : Int)+1) * 2375543737182037385941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 680539275140587023458 rfl
  have hBridge5 : (rdn q11EdgeS003G004082P02AtanRatio) = N3.frac (126900813398) 1099511627776 := root129_rdn_cert (126900813398 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126900813398 : Int) * 549755813888 = (63450406699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082P02AtanRatio) = q11EdgeS003G004082P02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082P02AtanUp_exact : rup q11EdgeS003G004082P02AtanRatio = q11EdgeS003G004082P02AtanUp := by
  have hBridge1 : q11EdgeS003G004082P02AtanRatio = N3.frac (274174847175000000000) (2375543737182037385941) := rfl
  have hInt2 : 0 < (2375543737182037385941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((126900813399 : Int)-1) * 2375543737182037385941 < (274174847175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1695004462041450362481 rfl
  have hInt4 : (274174847175000000000 : Int) * 1099511627776 ≤ (126900813399 : Int) * 2375543737182037385941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 680539275140587023459 rfl
  have hBridge5 : (rup q11EdgeS003G004082P02AtanRatio) = N3.frac (126900813399) 1099511627776 := root129_rup_cert (126900813399 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P02AtanUp = N3.frac (126900813399) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126900813399 : Int) * 1099511627776 = (126900813399 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082P02AtanRatio) = q11EdgeS003G004082P02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082P02AtanH0 : Rat := ((8699298055285918462730252090232923295950219424037787560183740832510828286779922270094813167313257203055385412514733399997 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS003G004082P02AtanH1 : Rat := ((9560675003310995805489089598326760176231784183164173637494715338864661677482446093006216980310363 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS003G004082P02AtanH2 : Rat := ((18951471954360945966977081475843931569896904246821196715336516680610778317 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS003G004082P02AtanH3 : Rat := ((8950371216748955739990540451391140707050495626639 : Rat) / (693 * 2 ^ 156))
def q11EdgeS003G004082P02AtanH4 : Rat := ((3288312416947813693752575 : Rat) / (99 * 2 ^ 78))
def q11EdgeS003G004082P02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P02AtanP1 : Rat := ((4025954110268504076601 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G004082P02AtanP2 : Rat := ((16208306497987862281559195999371355675713201 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G004082P02AtanP3 : Rat := ((65253898166065937252065441368380675791240567979403023436610909801 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G004082P02AtanP4 : Rat := ((262709199532715560282650191500741644460963025887391401300610393979250006103040005666401 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G004082P02AtanP5 : Rat := ((1057655181664084780416007952368375231795775282282036932901948647964368641041120327150290766038528808155983001 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G004082P02AtanP6 : Rat := ((4258071225867303489019252716161522562359747560947780746370432828999308980949806280407964941939883325432813392388543403256957859601 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G004082P02AtanH6_exact : hsum (-q11EdgeS003G004082P02AtanDown ^ 2) 6 0 = q11EdgeS003G004082P02AtanH6 := by
  have hBridge1 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63450406699 : Int) * (63450406699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4025954110268504076601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02AtanDown ^ 2) = (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) := pow_two q11EdgeS003G004082P02AtanDown
  have hBridge8 : (q11EdgeS003G004082P02AtanDown ^ 2) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P02AtanDown ^ 2)) = N3.frac (-4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082P02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082P02AtanH5_exact : hsum (-q11EdgeS003G004082P02AtanDown ^ 2) 5 1 = q11EdgeS003G004082P02AtanH5 := by
  have hBridge1 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63450406699 : Int) * (63450406699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4025954110268504076601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02AtanDown ^ 2) = (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) := pow_two q11EdgeS003G004082P02AtanDown
  have hBridge8 : (q11EdgeS003G004082P02AtanDown ^ 2) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P02AtanDown ^ 2)) = N3.frac (-4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4025954110268504076601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH6)) = q11EdgeS003G004082P02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P02AtanDown ^ 2) 5 0 q11EdgeS003G004082P02AtanH6 q11EdgeS003G004082P02AtanH5 q11EdgeS003G004082P02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2caa54a36001f832 : q11EdgeS003G004082P02AtanH4 = N3.frac (3288312416947813693752575) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P02AtanH4_exact : hsum (-q11EdgeS003G004082P02AtanDown ^ 2) 4 2 = q11EdgeS003G004082P02AtanH4 := by
  have hBridge1 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63450406699 : Int) * (63450406699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4025954110268504076601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02AtanDown ^ 2) = (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) := pow_two q11EdgeS003G004082P02AtanDown
  have hBridge8 : (q11EdgeS003G004082P02AtanDown ^ 2) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P02AtanDown ^ 2)) = N3.frac (-4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P02AtanH4 = N3.frac (3288312416947813693752575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2caa54a36001f832
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4025954110268504076601 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4025954110268504076601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH5) = N3.frac (-4025954110268504076601) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4025954110268504076601 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3288312416947813693752575 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH5)) = N3.frac (3288312416947813693752575) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3288312416947813693752575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3288312416947813693752575 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH5)) = q11EdgeS003G004082P02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P02AtanDown ^ 2) 4 1 q11EdgeS003G004082P02AtanH5 q11EdgeS003G004082P02AtanH4 q11EdgeS003G004082P02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5c84467578542e5d : q11EdgeS003G004082P02AtanH3 = N3.frac (8950371216748955739990540451391140707050495626639) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P02AtanH3_exact : hsum (-q11EdgeS003G004082P02AtanDown ^ 2) 3 3 = q11EdgeS003G004082P02AtanH3 := by
  have hBridge1 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63450406699 : Int) * (63450406699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4025954110268504076601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02AtanDown ^ 2) = (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) := pow_two q11EdgeS003G004082P02AtanDown
  have hBridge8 : (q11EdgeS003G004082P02AtanDown ^ 2) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P02AtanDown ^ 2)) = N3.frac (-4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P02AtanH3 = N3.frac (8950371216748955739990540451391140707050495626639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5c84467578542e5d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P02AtanH4 = N3.frac (3288312416947813693752575) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2caa54a36001f832
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4025954110268504076601 : Int) * (3288312416947813693752575 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-13238594890858009484965635862980068152940997575 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH4) = N3.frac (-13238594890858009484965635862980068152940997575) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-13238594890858009484965635862980068152940997575 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8950371216748955739990540451391140707050495626639 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH4)) = N3.frac (8950371216748955739990540451391140707050495626639) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8950371216748955739990540451391140707050495626639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8950371216748955739990540451391140707050495626639 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH4)) = q11EdgeS003G004082P02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P02AtanDown ^ 2) 3 2 q11EdgeS003G004082P02AtanH4 q11EdgeS003G004082P02AtanH3 q11EdgeS003G004082P02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_234911682e015915 : q11EdgeS003G004082P02AtanH2 = N3.frac (18951471954360945966977081475843931569896904246821196715336516680610778317) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P02AtanH2_exact : hsum (-q11EdgeS003G004082P02AtanDown ^ 2) 2 4 = q11EdgeS003G004082P02AtanH2 := by
  have hBridge1 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63450406699 : Int) * (63450406699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4025954110268504076601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02AtanDown ^ 2) = (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) := pow_two q11EdgeS003G004082P02AtanDown
  have hBridge8 : (q11EdgeS003G004082P02AtanDown ^ 2) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P02AtanDown ^ 2)) = N3.frac (-4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P02AtanH2 = N3.frac (18951471954360945966977081475843931569896904246821196715336516680610778317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_234911682e015915
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P02AtanH3 = N3.frac (8950371216748955739990540451391140707050495626639) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_5c84467578542e5d
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4025954110268504076601 : Int) * (8950371216748955739990540451391140707050495626639 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-36033783788499370358412354877596596859513964807022963114800093552174039 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH3) = N3.frac (-36033783788499370358412354877596596859513964807022963114800093552174039) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-36033783788499370358412354877596596859513964807022963114800093552174039 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18951471954360945966977081475843931569896904246821196715336516680610778317 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH3)) = N3.frac (18951471954360945966977081475843931569896904246821196715336516680610778317) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18951471954360945966977081475843931569896904246821196715336516680610778317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18951471954360945966977081475843931569896904246821196715336516680610778317 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH3)) = q11EdgeS003G004082P02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P02AtanDown ^ 2) 2 3 q11EdgeS003G004082P02AtanH3 q11EdgeS003G004082P02AtanH2 q11EdgeS003G004082P02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6602a25c542838ec : q11EdgeS003G004082P02AtanH1 = N3.frac (9560675003310995805489089598326760176231784183164173637494715338864661677482446093006216980310363) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P02AtanH1_exact : hsum (-q11EdgeS003G004082P02AtanDown ^ 2) 1 5 = q11EdgeS003G004082P02AtanH1 := by
  have hBridge1 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63450406699 : Int) * (63450406699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4025954110268504076601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02AtanDown ^ 2) = (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) := pow_two q11EdgeS003G004082P02AtanDown
  have hBridge8 : (q11EdgeS003G004082P02AtanDown ^ 2) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P02AtanDown ^ 2)) = N3.frac (-4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P02AtanH1 = N3.frac (9560675003310995805489089598326760176231784183164173637494715338864661677482446093006216980310363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6602a25c542838ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P02AtanH2 = N3.frac (18951471954360945966977081475843931569896904246821196715336516680610778317) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_234911682e015915
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4025954110268504076601 : Int) * (18951471954360945966977081475843931569896904246821196715336516680610778317 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-76297756410297730316574740055398778323386611062130851914788790176993725941928263542693997860517 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH2) = N3.frac (-76297756410297730316574740055398778323386611062130851914788790176993725941928263542693997860517) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-76297756410297730316574740055398778323386611062130851914788790176993725941928263542693997860517 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9560675003310995805489089598326760176231784183164173637494715338864661677482446093006216980310363 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH2)) = N3.frac (9560675003310995805489089598326760176231784183164173637494715338864661677482446093006216980310363) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9560675003310995805489089598326760176231784183164173637494715338864661677482446093006216980310363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9560675003310995805489089598326760176231784183164173637494715338864661677482446093006216980310363 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH2)) = q11EdgeS003G004082P02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P02AtanDown ^ 2) 1 4 q11EdgeS003G004082P02AtanH2 q11EdgeS003G004082P02AtanH1 q11EdgeS003G004082P02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e0af7efb5b79c701 : q11EdgeS003G004082P02AtanH0 = N3.frac (8699298055285918462730252090232923295950219424037787560183740832510828286779922270094813167313257203055385412514733399997) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P02AtanH0_exact : hsum (-q11EdgeS003G004082P02AtanDown ^ 2) 0 6 = q11EdgeS003G004082P02AtanH0 := by
  have hBridge1 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (63450406699 : Int) * (63450406699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4025954110268504076601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P02AtanDown ^ 2) = (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) := pow_two q11EdgeS003G004082P02AtanDown
  have hBridge8 : (q11EdgeS003G004082P02AtanDown ^ 2) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P02AtanDown ^ 2)) = N3.frac (-4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P02AtanH0 = N3.frac (8699298055285918462730252090232923295950219424037787560183740832510828286779922270094813167313257203055385412514733399997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e0af7efb5b79c701
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P02AtanH1 = N3.frac (9560675003310995805489089598326760176231784183164173637494715338864661677482446093006216980310363) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_6602a25c542838ec
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4025954110268504076601 : Int) * (9560675003310995805489089598326760176231784183164173637494715338864661677482446093006216980310363 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-38490838826521247384747842374924501464263556580629892900472712814702973267299155092414517370021689449892410615706116163 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH1) = N3.frac (-38490838826521247384747842374924501464263556580629892900472712814702973267299155092414517370021689449892410615706116163) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-38490838826521247384747842374924501464263556580629892900472712814702973267299155092414517370021689449892410615706116163 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8699298055285918462730252090232923295950219424037787560183740832510828286779922270094813167313257203055385412514733399997 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH1)) = N3.frac (8699298055285918462730252090232923295950219424037787560183740832510828286779922270094813167313257203055385412514733399997) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8699298055285918462730252090232923295950219424037787560183740832510828286779922270094813167313257203055385412514733399997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8699298055285918462730252090232923295950219424037787560183740832510828286779922270094813167313257203055385412514733399997 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P02AtanDown ^ 2)) * q11EdgeS003G004082P02AtanH1)) = q11EdgeS003G004082P02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P02AtanDown ^ 2) 0 5 q11EdgeS003G004082P02AtanH1 q11EdgeS003G004082P02AtanH0 q11EdgeS003G004082P02AtanH1_exact hBridge33
theorem q11EdgeS003G004082P02AtanP0_exact : (q11EdgeS003G004082P02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P02AtanP0 := by
  have hBridge1 : q11EdgeS003G004082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5010aae0f402fbae : q11EdgeS003G004082P02AtanP1 = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P02AtanP1_exact : (q11EdgeS003G004082P02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P02AtanP1 := by
  have hBridge1 : q11EdgeS003G004082P02AtanP1 = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5010aae0f402fbae
  have hBridge2 : q11EdgeS003G004082P02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63450406699 : Int) * (63450406699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4025954110268504076601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P02AtanDown ^ 2) = (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) := pow_two q11EdgeS003G004082P02AtanDown
  have hBridge10 : (q11EdgeS003G004082P02AtanDown ^ 2) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4025954110268504076601 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4025954110268504076601 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P02AtanP0 * (q11EdgeS003G004082P02AtanDown ^ 2)) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4025954110268504076601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4025954110268504076601 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P02AtanP0 * (q11EdgeS003G004082P02AtanDown ^ 2)) = q11EdgeS003G004082P02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P02AtanDown ^ 2) 0 q11EdgeS003G004082P02AtanP0 q11EdgeS003G004082P02AtanP1 q11EdgeS003G004082P02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_03df9510045a1762 : q11EdgeS003G004082P02AtanP2 = N3.frac (16208306497987862281559195999371355675713201) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P02AtanP2_exact : (q11EdgeS003G004082P02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P02AtanP2 := by
  have hBridge1 : q11EdgeS003G004082P02AtanP2 = N3.frac (16208306497987862281559195999371355675713201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_03df9510045a1762
  have hBridge2 : q11EdgeS003G004082P02AtanP1 = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_5010aae0f402fbae
  have hBridge3 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63450406699 : Int) * (63450406699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4025954110268504076601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P02AtanDown ^ 2) = (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) := pow_two q11EdgeS003G004082P02AtanDown
  have hBridge10 : (q11EdgeS003G004082P02AtanDown ^ 2) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4025954110268504076601 : Int) * (4025954110268504076601 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (16208306497987862281559195999371355675713201 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P02AtanP1 * (q11EdgeS003G004082P02AtanDown ^ 2)) = N3.frac (16208306497987862281559195999371355675713201) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16208306497987862281559195999371355675713201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (16208306497987862281559195999371355675713201 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P02AtanP1 * (q11EdgeS003G004082P02AtanDown ^ 2)) = q11EdgeS003G004082P02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P02AtanDown ^ 2) 1 q11EdgeS003G004082P02AtanP1 q11EdgeS003G004082P02AtanP2 q11EdgeS003G004082P02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6853dafa138fa838 : q11EdgeS003G004082P02AtanP3 = N3.frac (65253898166065937252065441368380675791240567979403023436610909801) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P02AtanP3_exact : (q11EdgeS003G004082P02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P02AtanP3 := by
  have hBridge1 : q11EdgeS003G004082P02AtanP3 = N3.frac (65253898166065937252065441368380675791240567979403023436610909801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6853dafa138fa838
  have hBridge2 : q11EdgeS003G004082P02AtanP2 = N3.frac (16208306497987862281559195999371355675713201) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_03df9510045a1762
  have hBridge3 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63450406699 : Int) * (63450406699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4025954110268504076601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P02AtanDown ^ 2) = (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) := pow_two q11EdgeS003G004082P02AtanDown
  have hBridge10 : (q11EdgeS003G004082P02AtanDown ^ 2) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16208306497987862281559195999371355675713201 : Int) * (4025954110268504076601 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (65253898166065937252065441368380675791240567979403023436610909801 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P02AtanP2 * (q11EdgeS003G004082P02AtanDown ^ 2)) = N3.frac (65253898166065937252065441368380675791240567979403023436610909801) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65253898166065937252065441368380675791240567979403023436610909801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (65253898166065937252065441368380675791240567979403023436610909801 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P02AtanP2 * (q11EdgeS003G004082P02AtanDown ^ 2)) = q11EdgeS003G004082P02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P02AtanDown ^ 2) 2 q11EdgeS003G004082P02AtanP2 q11EdgeS003G004082P02AtanP3 q11EdgeS003G004082P02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bb0ac0cca19a2a98 : q11EdgeS003G004082P02AtanP4 = N3.frac (262709199532715560282650191500741644460963025887391401300610393979250006103040005666401) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P02AtanP4_exact : (q11EdgeS003G004082P02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P02AtanP4 := by
  have hBridge1 : q11EdgeS003G004082P02AtanP4 = N3.frac (262709199532715560282650191500741644460963025887391401300610393979250006103040005666401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bb0ac0cca19a2a98
  have hBridge2 : q11EdgeS003G004082P02AtanP3 = N3.frac (65253898166065937252065441368380675791240567979403023436610909801) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6853dafa138fa838
  have hBridge3 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63450406699 : Int) * (63450406699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4025954110268504076601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P02AtanDown ^ 2) = (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) := pow_two q11EdgeS003G004082P02AtanDown
  have hBridge10 : (q11EdgeS003G004082P02AtanDown ^ 2) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65253898166065937252065441368380675791240567979403023436610909801 : Int) * (4025954110268504076601 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (262709199532715560282650191500741644460963025887391401300610393979250006103040005666401 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P02AtanP3 * (q11EdgeS003G004082P02AtanDown ^ 2)) = N3.frac (262709199532715560282650191500741644460963025887391401300610393979250006103040005666401) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262709199532715560282650191500741644460963025887391401300610393979250006103040005666401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (262709199532715560282650191500741644460963025887391401300610393979250006103040005666401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P02AtanP3 * (q11EdgeS003G004082P02AtanDown ^ 2)) = q11EdgeS003G004082P02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P02AtanDown ^ 2) 3 q11EdgeS003G004082P02AtanP3 q11EdgeS003G004082P02AtanP4 q11EdgeS003G004082P02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_298ef91ed1b14bad : q11EdgeS003G004082P02AtanP5 = N3.frac (1057655181664084780416007952368375231795775282282036932901948647964368641041120327150290766038528808155983001) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P02AtanP5_exact : (q11EdgeS003G004082P02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P02AtanP5 := by
  have hBridge1 : q11EdgeS003G004082P02AtanP5 = N3.frac (1057655181664084780416007952368375231795775282282036932901948647964368641041120327150290766038528808155983001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_298ef91ed1b14bad
  have hBridge2 : q11EdgeS003G004082P02AtanP4 = N3.frac (262709199532715560282650191500741644460963025887391401300610393979250006103040005666401) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_bb0ac0cca19a2a98
  have hBridge3 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63450406699 : Int) * (63450406699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4025954110268504076601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P02AtanDown ^ 2) = (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) := pow_two q11EdgeS003G004082P02AtanDown
  have hBridge10 : (q11EdgeS003G004082P02AtanDown ^ 2) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (262709199532715560282650191500741644460963025887391401300610393979250006103040005666401 : Int) * (4025954110268504076601 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1057655181664084780416007952368375231795775282282036932901948647964368641041120327150290766038528808155983001 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P02AtanP4 * (q11EdgeS003G004082P02AtanDown ^ 2)) = N3.frac (1057655181664084780416007952368375231795775282282036932901948647964368641041120327150290766038528808155983001) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1057655181664084780416007952368375231795775282282036932901948647964368641041120327150290766038528808155983001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1057655181664084780416007952368375231795775282282036932901948647964368641041120327150290766038528808155983001 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P02AtanP4 * (q11EdgeS003G004082P02AtanDown ^ 2)) = q11EdgeS003G004082P02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P02AtanDown ^ 2) 4 q11EdgeS003G004082P02AtanP4 q11EdgeS003G004082P02AtanP5 q11EdgeS003G004082P02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_1b981b2dc9bcf6f1 : q11EdgeS003G004082P02AtanP6 = N3.frac (4258071225867303489019252716161522562359747560947780746370432828999308980949806280407964941939883325432813392388543403256957859601) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P02AtanP6_exact : (q11EdgeS003G004082P02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P02AtanP6 := by
  have hBridge1 : q11EdgeS003G004082P02AtanP6 = N3.frac (4258071225867303489019252716161522562359747560947780746370432828999308980949806280407964941939883325432813392388543403256957859601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b981b2dc9bcf6f1
  have hBridge2 : q11EdgeS003G004082P02AtanP5 = N3.frac (1057655181664084780416007952368375231795775282282036932901948647964368641041120327150290766038528808155983001) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_298ef91ed1b14bad
  have hBridge3 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (63450406699 : Int) * (63450406699 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4025954110268504076601 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P02AtanDown ^ 2) = (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanDown) := pow_two q11EdgeS003G004082P02AtanDown
  have hBridge10 : (q11EdgeS003G004082P02AtanDown ^ 2) = N3.frac (4025954110268504076601) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1057655181664084780416007952368375231795775282282036932901948647964368641041120327150290766038528808155983001 : Int) * (4025954110268504076601 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (4258071225867303489019252716161522562359747560947780746370432828999308980949806280407964941939883325432813392388543403256957859601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P02AtanP5 * (q11EdgeS003G004082P02AtanDown ^ 2)) = N3.frac (4258071225867303489019252716161522562359747560947780746370432828999308980949806280407964941939883325432813392388543403256957859601) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4258071225867303489019252716161522562359747560947780746370432828999308980949806280407964941939883325432813392388543403256957859601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (4258071225867303489019252716161522562359747560947780746370432828999308980949806280407964941939883325432813392388543403256957859601 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P02AtanP5 * (q11EdgeS003G004082P02AtanDown ^ 2)) = q11EdgeS003G004082P02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P02AtanDown ^ 2) 5 q11EdgeS003G004082P02AtanP5 q11EdgeS003G004082P02AtanP6 q11EdgeS003G004082P02AtanP5_exact hBridge19
def q11EdgeS003G004082P02AtanSeries : QI := ⟨((2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981 : Rat) / (45045 * 2 ^ 507)), ((2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G004082P02AtanShifted : QI := ⟨((2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981 : Rat) / (45045 * 2 ^ 507)), ((2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS003G004082P02AtanPositive : QI := ⟨((524098332363347415232228252703678183732812708796142547457873444008370790338198084846739353922743508678747932887833361476929192103230783144903164491274074758389676995413721 : Rat) / (859165191650390625 * 2 ^ 507)), ((524098332363710531447604985910578427977830695579214274441251533366458354503624520141269325917191833650971772555179360957638277992315737198564510841066654383505182165399847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS003G004082P02AtanValue : QI := ⟨((1600767023625 : Rat) / 1099511627776), ((1600767023627 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_67a823b3785e4727 : q11EdgeS003G004082P02AtanSeries.lo = N3.frac (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dae785f48742376a : q11EdgeS003G004082P02AtanSeries.hi = N3.frac (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P02AtanSeries_exact : atser q11EdgeS003G004082P02AtanRatio = q11EdgeS003G004082P02AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082P02AtanRatio q11EdgeS003G004082P02AtanDown q11EdgeS003G004082P02AtanUp q11EdgeS003G004082P02AtanH0 q11EdgeS003G004082P02AtanP6 q11EdgeS003G004082P02AtanSeries
    q11EdgeS003G004082P02AtanDown_exact q11EdgeS003G004082P02AtanUp_exact q11EdgeS003G004082P02AtanH0_exact q11EdgeS003G004082P02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P02AtanDown = N3.frac (63450406699) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G004082P02AtanUp = N3.frac (126900813399) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G004082P02AtanH0 = N3.frac (8699298055285918462730252090232923295950219424037787560183740832510828286779922270094813167313257203055385412514733399997) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e0af7efb5b79c701
  have hBridge7 : q11EdgeS003G004082P02AtanP6 = N3.frac (4258071225867303489019252716161522562359747560947780746370432828999308980949806280407964941939883325432813392388543403256957859601) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_1b981b2dc9bcf6f1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (63450406699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63450406699 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G004082P02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (63450406699 : Int) * (8699298055285918462730252090232923295950219424037787560183740832510828286779922270094813167313257203055385412514733399997 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (551973999603711313187987369056073828767712962113487157437821294990024896117539473145123220756446502668255429846251718559368695379903 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanH0) = N3.frac (551973999603711313187987369056073828767712962113487157437821294990024896117539473145123220756446502668255429846251718559368695379903) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (63450406699 : Int) * (4258071225867303489019252716161522562359747560947780746370432828999308980949806280407964941939883325432813392388543403256957859601 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (270176351034589895384733265481509016756790571889109978258685731108667276031228451797149811205019519007320579946826949964867537393187991867099 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanP6) = N3.frac (270176351034589895384733265481509016756790571889109978258685731108667276031228451797149811205019519007320579946826949964867537393187991867099) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (270176351034589895384733265481509016756790571889109978258685731108667276031228451797149811205019519007320579946826949964867537393187991867099 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (270176351034589895384733265481509016756790571889109978258685731108667276031228451797149811205019519007320579946826949964867537393187991867099 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanP6) / (13 : Rat)) = N3.frac (270176351034589895384733265481509016756790571889109978258685731108667276031228451797149811205019519007320579946826949964867537393187991867099) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((551973999603711313187987369056073828767712962113487157437821294990024896117539473145123220756446502668255429846251718559368695379903 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (270176351034589895384733265481509016756790571889109978258685731108667276031228451797149811205019519007320579946826949964867537393187991867099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanH0) - ((q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanP6) / (13 : Rat))) = N3.frac (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((551973999603711313187987369056073828767712962113487157437821294990024896117539473145123220756446502668255429846251718559368695379903 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (270176351034589895384733265481509016756790571889109978258685731108667276031228451797149811205019519007320579946826949964867537393187991867099 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2168710764600801681412245189491108236377607130067384691373487647943877179076427848171900613569333931782347070440630038453970639387566895494239117377660736051 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanH0) + ((q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanP6) / (13 : Rat))) = N3.frac (2168710764600801681412245189491108236377607130067384691373487647943877179076427848171900613569333931782347070440630038453970639387566895494239117377660736051) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((126900813399 : Int) * 549755813888 - (63450406699 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G004082P02AtanUp - q11EdgeS003G004082P02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2168710764600801681412245189491108236377607130067384691373487647943877179076427848171900613569333931782347070440630038453970639387566895494239117377660736051 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanH0) + ((q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P02AtanUp - q11EdgeS003G004082P02AtanDown)) = N3.frac (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G004082P02AtanSeries.lo = N3.frac (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67a823b3785e4727
  have hBridge52 : q11EdgeS003G004082P02AtanSeries.hi = N3.frac (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dae785f48742376a
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanH0) - ((q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanP6) / (13 : Rat))) = q11EdgeS003G004082P02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanH0) + ((q11EdgeS003G004082P02AtanDown * q11EdgeS003G004082P02AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P02AtanUp - q11EdgeS003G004082P02AtanDown)) = q11EdgeS003G004082P02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_7d2073e8112aceb6 : q11EdgeS003G004082P02AtanShifted.lo = N3.frac (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f6f1bb5d13ea0657 : q11EdgeS003G004082P02AtanShifted.hi = N3.frac (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P02AtanShifted_exact : atanS q11EdgeS003G004082P02AtanReduced = q11EdgeS003G004082P02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082P02AtanReduced q11EdgeS003G004082P02AtanRatio q11EdgeS003G004082P02AtanIndex q11EdgeS003G004082P02AtanSeries q11EdgeS003G004082P02AtanShifted
    q11EdgeS003G004082P02AtanIndex_exact q11EdgeS003G004082P02AtanRatio_exact q11EdgeS003G004082P02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P02AtanSeries.lo = N3.frac (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_67a823b3785e4727
  have hBridge5 : q11EdgeS003G004082P02AtanSeries.hi = N3.frac (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_dae785f48742376a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G004082P02AtanSeries.lo) = N3.frac (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G004082P02AtanSeries.hi) = N3.frac (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G004082P02AtanShifted.lo = N3.frac (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d2073e8112aceb6
  have hBridge17 : q11EdgeS003G004082P02AtanShifted.hi = N3.frac (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f6f1bb5d13ea0657
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G004082P02AtanSeries.lo) = q11EdgeS003G004082P02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G004082P02AtanSeries.hi) = q11EdgeS003G004082P02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G004082P02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e21b252f5ce74278 : q11EdgeS003G004082P02AtanPositive.lo = N3.frac (524098332363347415232228252703678183732812708796142547457873444008370790338198084846739353922743508678747932887833361476929192103230783144903164491274074758389676995413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a1821477f624e1c : q11EdgeS003G004082P02AtanPositive.hi = N3.frac (524098332363710531447604985910578427977830695579214274441251533366458354503624520141269325917191833650971772555179360957638277992315737198564510841066654383505182165399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G004082P02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P02AtanPositive_exact : atanP q11EdgeS003G004082P02AtanMagnitude = q11EdgeS003G004082P02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082P02AtanMagnitude q11EdgeS003G004082P02AtanReduced q11EdgeS003G004082P02AtanShifted q11EdgeS003G004082P02AtanPositive
    q11EdgeS003G004082P02AtanReduced_exact q11EdgeS003G004082P02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P02AtanMagnitude = N3.frac (2375543737182037385941) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (1 : Int) * 274174847175000000000 < (2375543737182037385941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2101368890007037385940 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082P02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082P02AtanShifted.lo = N3.frac (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_7d2073e8112aceb6
  have hBridge24 : q11EdgeS003G004082P02AtanShifted.hi = N3.frac (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f6f1bb5d13ea0657
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2168710764617967106637951228317107265578783054901667601937006156914879464873098364526287374111120942086606713487614218643468168846590998773593797652516917811 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (524098332363347415232228252703678183732812708796142547457873444008370790338198084846739353922743508678747932887833361476929192103230783144903164491274074758389676995413721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P02AtanShifted.hi) = N3.frac (524098332363347415232228252703678183732812708796142547457873444008370790338198084846739353922743508678747932887833361476929192103230783144903164491274074758389676995413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (2168710764598929359299575481516092034847820272581260132710296115794544486959844783949004200398379683590696285173909306834939128624310363460104324594021739981 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (524098332363710531447604985910578427977830695579214274441251533366458354503624520141269325917191833650971772555179360957638277992315737198564510841066654383505182165399847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P02AtanShifted.lo) = N3.frac (524098332363710531447604985910578427977830695579214274441251533366458354503624520141269325917191833650971772555179360957638277992315737198564510841066654383505182165399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082P02AtanPositive.lo = N3.frac (524098332363347415232228252703678183732812708796142547457873444008370790338198084846739353922743508678747932887833361476929192103230783144903164491274074758389676995413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e21b252f5ce74278
  have hBridge46 : q11EdgeS003G004082P02AtanPositive.hi = N3.frac (524098332363710531447604985910578427977830695579214274441251533366458354503624520141269325917191833650971772555179360957638277992315737198564510841066654383505182165399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a1821477f624e1c
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (524098332363347415232228252703678183732812708796142547457873444008370790338198084846739353922743508678747932887833361476929192103230783144903164491274074758389676995413721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (524098332363347415232228252703678183732812708796142547457873444008370790338198084846739353922743508678747932887833361476929192103230783144903164491274074758389676995413721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P02AtanShifted.hi) = q11EdgeS003G004082P02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (524098332363710531447604985910578427977830695579214274441251533366458354503624520141269325917191833650971772555179360957638277992315737198564510841066654383505182165399847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (524098332363710531447604985910578427977830695579214274441251533366458354503624520141269325917191833650971772555179360957638277992315737198564510841066654383505182165399847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P02AtanShifted.lo) = q11EdgeS003G004082P02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082P02AtanValue_exact : atanI q11EdgeS003G004082P02AtanArgument = q11EdgeS003G004082P02AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082P02AtanArgument q11EdgeS003G004082P02AtanMagnitude q11EdgeS003G004082P02AtanPositive q11EdgeS003G004082P02AtanValue
    q11EdgeS003G004082P02AtanMagnitude_exact q11EdgeS003G004082P02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P02AtanArgument = N3.frac (2375543737182037385941) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (0 : Int) * 274174847175000000000 ≤ (2375543737182037385941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2375543737182037385941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082P02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P02AtanPositive.lo = N3.frac (524098332363347415232228252703678183732812708796142547457873444008370790338198084846739353922743508678747932887833361476929192103230783144903164491274074758389676995413721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e21b252f5ce74278
  have hBridge10 : q11EdgeS003G004082P02AtanPositive.hi = N3.frac (524098332363710531447604985910578427977830695579214274441251533366458354503624520141269325917191833650971772555179360957638277992315737198564510841066654383505182165399847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4a1821477f624e1c
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1600767023625 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (524098332363347415232228252703678183732812708796142547457873444008370790338198084846739353922743508678747932887833361476929192103230783144903164491274074758389676995413721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10891622755459375452781801564848111550008478666111129604767729943615713695358056038565848873382065198628094111488898544123333626498218048013062743747665742201263275114496 rfl
  have hInt13 : (524098332363347415232228252703678183732812708796142547457873444008370790338198084846739353922743508678747932887833361476929192103230783144903164491274074758389676995413721 : Int) * 1099511627776 < ((1600767023625 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 349093435673939331907433359308196819630652265874928551650786126686975953440990980398731273462605124154061580416162330456389828778554046429738850159727534257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS003G004082P02AtanPositive.lo) = N3.frac (1600767023625) 1099511627776 := root129_rdn_cert (1600767023625 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1600767023627 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (524098332363710531447604985910578427977830695579214274441251533366458354503624520141269325917191833650971772555179360957638277992315737198564510841066654383505182165399847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 50157065366793197488726785783506006622996070982576573712854499183890858428796516036839751863858815122376662419935406164400193912802531282416253417113407210190240871350271 rfl
  have hInt17 : (524098332363710531447604985910578427977830695579214274441251533366458354503624520141269325917191833650971772555179360957638277992315737198564510841066654383505182165399847 : Int) * 1099511627776 ≤ (1600767023627 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 309827993062605509871488375089538924557664673558463107542699357446700808707552520400457370472128374230313012107715822836112968492249733195335659486361792789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS003G004082P02AtanPositive.hi) = N3.frac (1600767023627) 1099511627776 := root129_rup_cert (1600767023627 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082P02AtanValue.lo = N3.frac (1600767023625) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G004082P02AtanValue.hi = N3.frac (1600767023627) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1600767023625 : Int) * 1099511627776 = (1600767023625 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082P02AtanPositive.lo) = q11EdgeS003G004082P02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1600767023627 : Int) * 1099511627776 = (1600767023627 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082P02AtanPositive.hi) = q11EdgeS003G004082P02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082P02 : EV := ⟨⟨((-99594068283 : Rat) / 274877906944), ((-398376273129 : Rat) / 1099511627776)⟩, ⟨((1406422539813 : Rat) / 2199023255552), ((1406422539815 : Rat) / 2199023255552)⟩, ⟨((1600767023625 : Rat) / 1099511627776), ((1600767023627 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G004082P02AtU_exact : edge q11EdgeS003G004082P02U q11EdgeS003G004082Y = q11EdgeS003G004082P02 := by
  refine q11Edge082_exact q11EdgeS003G004082P02U q11EdgeS003G004082Y q11EdgeS003G004082P02LogArgument q11EdgeS003G004082P02AtanArgument q11EdgeS003G004082P02LogValue q11EdgeS003G004082P02AtanValue q11EdgeS003G004082P02
    q11EdgeS003G004082P02LogArgument_exact q11EdgeS003G004082P02AtanArgument_exact q11EdgeS003G004082P02LogValue_exact q11EdgeS003G004082P02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P02U = N3.frac (2375543737182037385941) (1261467645059924045000) := rfl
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
  have hInt18 : (0 : Int) * 1261467645059924045000 ≤ (2375543737182037385941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2375543737182037385941 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082P02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082P02LogValue.lo = N3.frac (1406422539813) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G004082P02LogValue.hi = N3.frac (1406422539815) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1406422539813 : Int) * (2199023255552 : Int) = (1406422539813 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P02LogValue.lo) = N3.frac (1406422539813) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1406422539815 : Int) * (2199023255552 : Int) = (1406422539815 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P02LogValue.hi) = N3.frac (1406422539815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082P02AtanValue.lo = N3.frac (1600767023625) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G004082P02AtanValue.hi = N3.frac (1600767023627) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1406422539813 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-792600715739 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P02LogValue.lo) - (1 : Rat)) = N3.frac (-792600715739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2375543737182037385941 : Int) * (-792600715739 : Int) * (2773996687613188983561744547840000 : Int) = (-1882857666359781739031093176025399 : Int) * 1261467645059924045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P02LogValue.lo) - (1 : Rat))) = N3.frac (-1882857666359781739031093176025399) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (1600767023625 : Int) * (4334369824395607786815225856 : Int) = (1371531418953637467216796875 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082P02AtanValue.lo) = N3.frac (1371531418953637467216796875) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1882857666359781739031093176025399 : Int) * 4334369824395607786815225856 + (1371531418953637467216796875 : Int) * 2773996687613188983561744547840000) * (2773996687613188983561744547840000 : Int) = (-1005077558229453760012343176025399 : Int) * 2773996687613188983561744547840000 * 4334369824395607786815225856 := rfl
  have hBridge57 : ((q11EdgeS003G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P02AtanValue.lo)) = N3.frac (-1005077558229453760012343176025399) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1406422539815 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-792600715737 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P02LogValue.hi) - (1 : Rat)) = N3.frac (-792600715737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2375543737182037385941 : Int) * (-792600715737 : Int) * (2773996687613188983561744547840000 : Int) = (-1882857666355030651556729101253517 : Int) * 1261467645059924045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P02LogValue.hi) - (1 : Rat))) = N3.frac (-1882857666355030651556729101253517) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (1600767023627 : Int) * (4334369824395607786815225856 : Int) = (1371531418955351060011640625 : Int) * 252293529011984809 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082P02AtanValue.hi) = N3.frac (1371531418955351060011640625) (4334369824395607786815225856) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4334369824395607786815225856 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (24548643253214061801431367680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1882857666355030651556729101253517 : Int) * 4334369824395607786815225856 + (1371531418955351060011640625 : Int) * 2773996687613188983561744547840000) * (24548643253214061801431367680000 : Int) = (-8894491665695628080967071692509 : Int) * 2773996687613188983561744547840000 * 4334369824395607786815225856 := rfl
  have hBridge77 : ((q11EdgeS003G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P02AtanValue.hi)) = N3.frac (-8894491665695628080967071692509) (24548643253214061801431367680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2773996687613188983561744547840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-398376273132 : Int) * 2773996687613188983561744547840000 ≤ (-1005077558229453760012343176025399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1860927502431900853107528224997376 rfl
  have hInt80 : (-1005077558229453760012343176025399 : Int) * 1099511627776 < ((-398376273132 : Int)+1) * 2773996687613188983561744547840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 913069185181288130454216322842623 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P02AtanValue.lo))) = N3.frac (-398376273132) 1099511627776 := root129_rdn_cert (-398376273132 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (24548643253214061801431367680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-398376273129 : Int)-1) * 24548643253214061801431367680000 < (-8894491665695628080967071692509 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24271183892922234950472502870015 rfl
  have hInt84 : (-8894491665695628080967071692509 : Int) * 1099511627776 ≤ (-398376273129 : Int) * 24548643253214061801431367680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 277459360291826850958864809984 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P02AtanValue.hi))) = N3.frac (-398376273129) 1099511627776 := root129_rup_cert (-398376273129 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082P02.g.lo = N3.frac (-99594068283) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-398376273132 : Int) * 274877906944 = (-99594068283 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P02LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P02AtanValue.lo))) = q11EdgeS003G004082P02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082P02.g.hi = N3.frac (-398376273129) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-398376273129 : Int) * 1099511627776 = (-398376273129 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082P02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P02LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P02AtanValue.hi))) = q11EdgeS003G004082P02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082P02.l.lo = N3.frac (1406422539813) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1406422539813 : Int) * 2199023255552 = (1406422539813 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P02LogValue.lo) = q11EdgeS003G004082P02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082P02.l.hi = N3.frac (1406422539815) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1406422539815 : Int) * 2199023255552 = (1406422539815 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P02LogValue.hi) = q11EdgeS003G004082P02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082P02.a.lo = N3.frac (1600767023625) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1600767023625 : Int) * 1099511627776 = (1600767023625 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G004082P02AtanValue.lo = q11EdgeS003G004082P02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082P02.a.hi = N3.frac (1600767023627) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1600767023627 : Int) * 1099511627776 = (1600767023627 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G004082P02AtanValue.hi = q11EdgeS003G004082P02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082P02_exact : edge (q11EdgeS003G004082X - pinnedEdge 2) q11EdgeS003G004082Y = q11EdgeS003G004082P02 := by
  rw [q11EdgeS003G004082P02U_exact]
  exact q11EdgeS003G004082P02AtU_exact

end Li2Lean.P0.Q11Data
end
