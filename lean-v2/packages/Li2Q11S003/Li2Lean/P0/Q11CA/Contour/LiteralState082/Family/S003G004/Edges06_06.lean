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
def q11EdgeS003G004082P06U : Rat := ((1744809914652075363441 : Rat) / 1261467645059924045000)
def q11EdgeS003G004082P06LogArgument : Rat := ((3119533485091617119519847187754712239360481 : Rat) / 1591300619533030512853638941169162025000000)
def q11EdgeS003G004082P06AtanArgument : Rat := ((581603304884025121147 : Rat) / 91391615725000000000)
theorem q11EdgeS003G004082P06U_exact : q11EdgeS003G004082X - pinnedEdge 6 = q11EdgeS003G004082P06U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 32 - (32 : Int) * 1261467645059924045000) * (1261467645059924045000 : Int) = (1744809914652075363441 : Int) * 1261467645059924045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G004082X - pinnedEdge 6) = N3.frac (1744809914652075363441) (1261467645059924045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082P06U = N3.frac (1744809914652075363441) (1261467645059924045000) := rfl
  have hInt9 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1744809914652075363441 : Int) * 1261467645059924045000 = (1744809914652075363441 : Int) * 1261467645059924045000 := rfl
  have hBridge12 : (q11EdgeS003G004082X - pinnedEdge 6) = q11EdgeS003G004082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082P06LogArgument_exact : q11EdgeS003G004082P06U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082P06LogArgument := by
  have hBridge1 : q11EdgeS003G004082P06U = N3.frac (1744809914652075363441) (1261467645059924045000) := rfl
  have hInt2 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1744809914652075363441 : Int) * (1744809914652075363441 : Int) * (1591300619533030512853638941169162025000000 : Int) = (3044361638268182514039222187754712239360481 : Int) * 1261467645059924045000 * 1261467645059924045000 := rfl
  have hBridge6 : (q11EdgeS003G004082P06U * q11EdgeS003G004082P06U) = N3.frac (3044361638268182514039222187754712239360481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06U ^ 2) = (q11EdgeS003G004082P06U * q11EdgeS003G004082P06U) := pow_two q11EdgeS003G004082P06U
  have hBridge8 : (q11EdgeS003G004082P06U ^ 2) = N3.frac (3044361638268182514039222187754712239360481) (1591300619533030512853638941169162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3044361638268182514039222187754712239360481 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 1591300619533030512853638941169162025000000) * (1591300619533030512853638941169162025000000 : Int) = (3119533485091617119519847187754712239360481 : Int) * 1591300619533030512853638941169162025000000 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082P06U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (3119533485091617119519847187754712239360481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082P06LogArgument = N3.frac (3119533485091617119519847187754712239360481) (1591300619533030512853638941169162025000000) := rfl
  have hInt23 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3119533485091617119519847187754712239360481 : Int) * 1591300619533030512853638941169162025000000 = (3119533485091617119519847187754712239360481 : Int) * 1591300619533030512853638941169162025000000 := rfl
  have hBridge26 : ((q11EdgeS003G004082P06U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082P06AtanArgument_exact : q11EdgeS003G004082P06U / q11EdgeS003G004082Y = q11EdgeS003G004082P06AtanArgument := by
  have hBridge1 : q11EdgeS003G004082P06U = N3.frac (1744809914652075363441) (1261467645059924045000) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1744809914652075363441 : Int) * 252293529011984809 * (91391615725000000000 : Int) = (581603304884025121147 : Int) * 1261467645059924045000 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082P06U / q11EdgeS003G004082Y) = N3.frac (581603304884025121147) (91391615725000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082P06AtanArgument = N3.frac (581603304884025121147) (91391615725000000000) := rfl
  have hInt10 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (581603304884025121147 : Int) * 91391615725000000000 = (581603304884025121147 : Int) * 91391615725000000000 := rfl
  have hBridge13 : (q11EdgeS003G004082P06U / q11EdgeS003G004082Y) = q11EdgeS003G004082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082P06LogK : Int := 1
def q11EdgeS003G004082P06LogDown : Rat := ((1077723246629 : Rat) / 1099511627776)
def q11EdgeS003G004082P06LogUp : Rat := ((538861623315 : Rat) / 549755813888)
def q11EdgeS003G004082P06LogY : Rat := ((-21788381147 : Rat) / 2177234874405)
theorem q11EdgeS003G004082P06LogK_exact : logRed q11EdgeS003G004082P06LogArgument = q11EdgeS003G004082P06LogK := by
  have hBridge1 : q11EdgeS003G004082P06LogArgument = N3.frac (3119533485091617119519847187754712239360481) (1591300619533030512853638941169162025000000) := rfl
  have hInt2 : (1591300619533030512853638941169162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-77774748823077136499045453276851459762079 : Int) * 3119533485091617119519847187754712239360481 + (152467063903598826689964412200086687733655 : Int) * 1591300619533030512853638941169162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082P06LogArgument.num = (3119533485091617119519847187754712239360481 : Int) ∧ q11EdgeS003G004082P06LogArgument.den = (1591300619533030512853638941169162025000000 : Nat) := N3.canonical hInt2 (-77774748823077136499045453276851459762079) (152467063903598826689964412200086687733655) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3119533485091617119519847187754712239360481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3119533485091617119519847187754712239360481 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3119533485091617119519847187754712239360481 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1591300619533030512853638941169162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1591300619533030512853638941169162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1591300619533030512853638941169162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3182601239066061025707277882338324050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3119533485091617119519847187754712239360481 : Int) * 1 * (3182601239066061025707277882338324050000000 : Int) = (3119533485091617119519847187754712239360481 : Int) * 1591300619533030512853638941169162025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082P06LogArgument / pow2z (1 : Int)) = N3.frac (3119533485091617119519847187754712239360481) (3182601239066061025707277882338324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3182601239066061025707277882338324050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3182601239066061025707277882338324049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3119533485091617119519847187754712239360481 : Int) * 3 ≤ (4 : Int) * 3182601239066061025707277882338324050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3371804500989392744269569966089159481918557 rfl
  have hBridge42 : (q11EdgeS003G004082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3182601239066061025707277882338324050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3182601239066061025707277882338324049999999 rfl
  have hInt45 : (2 : Int) * 3182601239066061025707277882338324050000000 ≤ (3119533485091617119519847187754712239360481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2993397977142729307144985798587488618081443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G004082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G004082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3119533485091617119519847187754712239360481 : Int) - (Nat.log2 1591300619533030512853638941169162025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G004082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G004082P06LogDown_exact : rdn (q11EdgeS003G004082P06LogArgument / pow2z q11EdgeS003G004082P06LogK) = q11EdgeS003G004082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G004082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P06LogArgument = N3.frac (3119533485091617119519847187754712239360481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3182601239066061025707277882338324050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3119533485091617119519847187754712239360481 : Int) * 1 * (3182601239066061025707277882338324050000000 : Int) = (3119533485091617119519847187754712239360481 : Int) * 1591300619533030512853638941169162025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P06LogArgument / pow2z q11EdgeS003G004082P06LogK) = N3.frac (3119533485091617119519847187754712239360481) (3182601239066061025707277882338324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3182601239066061025707277882338324050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1077723246629 : Int) * 3182601239066061025707277882338324050000000 ≤ (3119533485091617119519847187754712239360481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3068691143526174599417095557040474106320256 rfl
  have hInt18 : (3119533485091617119519847187754712239360481 : Int) * 1099511627776 < ((1077723246629 : Int)+1) * 3182601239066061025707277882338324050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 113910095539886426290182325297849943679743 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082P06LogArgument / pow2z q11EdgeS003G004082P06LogK)) = N3.frac (1077723246629) 1099511627776 := root129_rdn_cert (1077723246629 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P06LogDown = N3.frac (1077723246629) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1077723246629 : Int) * 1099511627776 = (1077723246629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082P06LogArgument / pow2z q11EdgeS003G004082P06LogK)) = q11EdgeS003G004082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P06LogUp_exact : rup (q11EdgeS003G004082P06LogArgument / pow2z q11EdgeS003G004082P06LogK) = q11EdgeS003G004082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G004082P06LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P06LogArgument = N3.frac (3119533485091617119519847187754712239360481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3182601239066061025707277882338324050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3119533485091617119519847187754712239360481 : Int) * 1 * (3182601239066061025707277882338324050000000 : Int) = (3119533485091617119519847187754712239360481 : Int) * 1591300619533030512853638941169162025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P06LogArgument / pow2z q11EdgeS003G004082P06LogK) = N3.frac (3119533485091617119519847187754712239360481) (3182601239066061025707277882338324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3182601239066061025707277882338324050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1077723246630 : Int)-1) * 3182601239066061025707277882338324050000000 < (3119533485091617119519847187754712239360481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3068691143526174599417095557040474106320255 rfl
  have hInt18 : (3119533485091617119519847187754712239360481 : Int) * 1099511627776 ≤ (1077723246630 : Int) * 3182601239066061025707277882338324050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 113910095539886426290182325297849943679744 rfl
  have hBridge19 : (rup (q11EdgeS003G004082P06LogArgument / pow2z q11EdgeS003G004082P06LogK)) = N3.frac (1077723246630) 1099511627776 := root129_rup_cert (1077723246630 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P06LogUp = N3.frac (538861623315) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1077723246630 : Int) * 549755813888 = (538861623315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082P06LogArgument / pow2z q11EdgeS003G004082P06LogK)) = q11EdgeS003G004082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P06LogY_exact : logCoordinate q11EdgeS003G004082P06LogDown = q11EdgeS003G004082P06LogY := by
  have hBridge1 : q11EdgeS003G004082P06LogDown = N3.frac (1077723246629) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1077723246629 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-21788381147 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082P06LogDown - (1 : Rat)) = N3.frac (-21788381147) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1077723246629 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2177234874405 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082P06LogDown + (1 : Rat)) = N3.frac (2177234874405) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-21788381147 : Int) * 1099511627776 * (2177234874405 : Int) = (-21788381147 : Int) * 1099511627776 * (2177234874405 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082P06LogDown - (1 : Rat)) / (q11EdgeS003G004082P06LogDown + (1 : Rat))) = N3.frac (-21788381147) (2177234874405) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082P06LogDown = ((q11EdgeS003G004082P06LogDown - (1 : Rat)) / (q11EdgeS003G004082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082P06LogDown = N3.frac (-21788381147) (2177234874405) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hInt23 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-21788381147 : Int) * 2177234874405 = (-21788381147 : Int) * 2177234874405 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082P06LogDown = q11EdgeS003G004082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082P06LogH0 : Rat := ((184313881382063333678982254914866768904880497192060702154211140237798522426124586542533339819011615652064524399797767241364668 : Rat) / 184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125)
def q11EdgeS003G004082P06LogH1 : Rat := ((12960979525593437235218824496998888096653476147357107850003572617222294790263124693928548497642178927 : Rat) / 38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125)
def q11EdgeS003G004082P06LogH2 : Rat := ((1640527374558577782978666747652651513099166406170940720639056045272203202528 : Rat) / 8202050103233445027708089511811282218835299775438939899542996020207916203125)
def q11EdgeS003G004082P06LogH3 : Rat := ((247199531496061386459610591339132555708206410592967 : Rat) / 1730261935233838784840237858934088816255894632448125)
def q11EdgeS003G004082P06LogH4 : Rat := ((5794237920395108874496084 : Rat) / 52143868681578917365144275)
def q11EdgeS003G004082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P06LogP1 : Rat := ((474733553006945035609 : Rat) / 4740351698325356124104025)
def q11EdgeS003G004082P06LogP2 : Rat := ((225371946350597891860792411073610278000881 : Rat) / 22470934223816088114808283882260893717609021200625)
def q11EdgeS003G004082P06LogP3 : Rat := ((106991624839109937070058302661825086378539163561097507878371529 : Rat) / 106520131210823961398806357296250418426432464616090128565493454807895015625)
def q11EdgeS003G004082P06LogP4 : Rat := ((50792514201856774427247575348614884760708274776836407838877705255548985309836776161 : Rat) / 504942884891069138425724038558722577241927608915552454678543072102910807351396624769060716500390625)
def q11EdgeS003G004082P06LogP5 : Rat := ((24112910733203181540769314968198272861791635044798380405493549929262195159279612744797864341415907317049 : Rat) / 2393606861950684395293841093756264543943536164949714310366443205499506460375134905368552233883996340614862729269890634765625)
def q11EdgeS003G004082P06LogP6 : Rat := ((11447207785712846467432165642661582461850494558093890539469990738643221140022756855280676742912730128699654054892948957797841 : Rat) / 11346538353171153016726335545544193752576837928157878336426058103897201399744564625955585536022037543098453063873858604505302363024793771718994140625)
theorem q11EdgeS003G004082P06LogH6_exact : hsum (q11EdgeS003G004082P06LogY ^ 2) 6 0 = q11EdgeS003G004082P06LogH6 := by
  have hBridge1 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hInt2 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21788381147 : Int) * (-21788381147 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 2177234874405 * 2177234874405 := rfl
  have hBridge6 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06LogY ^ 2) = (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) := pow_two q11EdgeS003G004082P06LogY
  have hBridge8 : (q11EdgeS003G004082P06LogY ^ 2) = N3.frac (474733553006945035609) (4740351698325356124104025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082P06LogH5_exact : hsum (q11EdgeS003G004082P06LogY ^ 2) 5 1 = q11EdgeS003G004082P06LogH5 := by
  have hBridge1 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hInt2 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21788381147 : Int) * (-21788381147 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 2177234874405 * 2177234874405 := rfl
  have hBridge6 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06LogY ^ 2) = (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) := pow_two q11EdgeS003G004082P06LogY
  have hBridge8 : (q11EdgeS003G004082P06LogY ^ 2) = N3.frac (474733553006945035609) (4740351698325356124104025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (474733553006945035609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4740351698325356124104025 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH6)) = q11EdgeS003G004082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P06LogY ^ 2) 5 0 q11EdgeS003G004082P06LogH6 q11EdgeS003G004082P06LogH5 q11EdgeS003G004082P06LogH6_exact hBridge32
theorem q11EdgeS003G004082P06LogH4_exact : hsum (q11EdgeS003G004082P06LogY ^ 2) 4 2 = q11EdgeS003G004082P06LogH4 := by
  have hBridge1 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hInt2 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21788381147 : Int) * (-21788381147 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 2177234874405 * 2177234874405 := rfl
  have hBridge6 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06LogY ^ 2) = (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) := pow_two q11EdgeS003G004082P06LogY
  have hBridge8 : (q11EdgeS003G004082P06LogY ^ 2) = N3.frac (474733553006945035609) (4740351698325356124104025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P06LogH4 = N3.frac (5794237920395108874496084) (52143868681578917365144275) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52143868681578917365144275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (474733553006945035609 : Int) * (1 : Int) * (52143868681578917365144275 : Int) = (474733553006945035609 : Int) * 4740351698325356124104025 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH5) = N3.frac (474733553006945035609) (52143868681578917365144275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52143868681578917365144275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52143868681578917365144275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52143868681578917365144275 + (474733553006945035609 : Int) * 9) * (52143868681578917365144275 : Int) = (5794237920395108874496084 : Int) * 9 * 52143868681578917365144275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH5)) = N3.frac (5794237920395108874496084) (52143868681578917365144275) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52143868681578917365144275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52143868681578917365144275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5794237920395108874496084 : Int) * 52143868681578917365144275 = (5794237920395108874496084 : Int) * 52143868681578917365144275 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH5)) = q11EdgeS003G004082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P06LogY ^ 2) 4 1 q11EdgeS003G004082P06LogH5 q11EdgeS003G004082P06LogH4 q11EdgeS003G004082P06LogH5_exact hBridge32
theorem q11EdgeS003G004082P06LogH3_exact : hsum (q11EdgeS003G004082P06LogY ^ 2) 3 3 = q11EdgeS003G004082P06LogH3 := by
  have hBridge1 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hInt2 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21788381147 : Int) * (-21788381147 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 2177234874405 * 2177234874405 := rfl
  have hBridge6 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06LogY ^ 2) = (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) := pow_two q11EdgeS003G004082P06LogY
  have hBridge8 : (q11EdgeS003G004082P06LogY ^ 2) = N3.frac (474733553006945035609) (4740351698325356124104025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P06LogH3 = N3.frac (247199531496061386459610591339132555708206410592967) (1730261935233838784840237858934088816255894632448125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P06LogH4 = N3.frac (5794237920395108874496084) (52143868681578917365144275) := rfl
  have hInt19 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52143868681578917365144275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (247180276461976969262891122704869830893699233206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (474733553006945035609 : Int) * (5794237920395108874496084 : Int) * (247180276461976969262891122704869830893699233206875 : Int) = (2750719154916742388495519180389259215311055156 : Int) * 4740351698325356124104025 * 52143868681578917365144275 := rfl
  have hBridge23 : ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH4) = N3.frac (2750719154916742388495519180389259215311055156) (247180276461976969262891122704869830893699233206875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (247180276461976969262891122704869830893699233206875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1730261935233838784840237858934088816255894632448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 247180276461976969262891122704869830893699233206875 + (2750719154916742388495519180389259215311055156 : Int) * 7) * (1730261935233838784840237858934088816255894632448125 : Int) = (247199531496061386459610591339132555708206410592967 : Int) * 7 * 247180276461976969262891122704869830893699233206875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH4)) = N3.frac (247199531496061386459610591339132555708206410592967) (1730261935233838784840237858934088816255894632448125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1730261935233838784840237858934088816255894632448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1730261935233838784840237858934088816255894632448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247199531496061386459610591339132555708206410592967 : Int) * 1730261935233838784840237858934088816255894632448125 = (247199531496061386459610591339132555708206410592967 : Int) * 1730261935233838784840237858934088816255894632448125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH4)) = q11EdgeS003G004082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P06LogY ^ 2) 3 2 q11EdgeS003G004082P06LogH4 q11EdgeS003G004082P06LogH3 q11EdgeS003G004082P06LogH4_exact hBridge32
theorem q11EdgeS003G004082P06LogH2_exact : hsum (q11EdgeS003G004082P06LogY ^ 2) 2 4 = q11EdgeS003G004082P06LogH2 := by
  have hBridge1 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hInt2 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21788381147 : Int) * (-21788381147 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 2177234874405 * 2177234874405 := rfl
  have hBridge6 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06LogY ^ 2) = (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) := pow_two q11EdgeS003G004082P06LogY
  have hBridge8 : (q11EdgeS003G004082P06LogY ^ 2) = N3.frac (474733553006945035609) (4740351698325356124104025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P06LogH2 = N3.frac (1640527374558577782978666747652651513099166406170940720639056045272203202528) (8202050103233445027708089511811282218835299775438939899542996020207916203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P06LogH3 = N3.frac (247199531496061386459610591339132555708206410592967) (1730261935233838784840237858934088816255894632448125) := rfl
  have hInt19 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1730261935233838784840237858934088816255894632448125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8202050103233445027708089511811282218835299775438939899542996020207916203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (474733553006945035609 : Int) * (247199531496061386459610591339132555708206410592967 : Int) * (8202050103233445027708089511811282218835299775438939899542996020207916203125 : Int) = (117353911888777437048845290395069332106451083152740730456841230619961903 : Int) * 4740351698325356124104025 * 1730261935233838784840237858934088816255894632448125 := rfl
  have hBridge23 : ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH3) = N3.frac (117353911888777437048845290395069332106451083152740730456841230619961903) (8202050103233445027708089511811282218835299775438939899542996020207916203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8202050103233445027708089511811282218835299775438939899542996020207916203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8202050103233445027708089511811282218835299775438939899542996020207916203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8202050103233445027708089511811282218835299775438939899542996020207916203125 + (117353911888777437048845290395069332106451083152740730456841230619961903 : Int) * 5) * (8202050103233445027708089511811282218835299775438939899542996020207916203125 : Int) = (1640527374558577782978666747652651513099166406170940720639056045272203202528 : Int) * 5 * 8202050103233445027708089511811282218835299775438939899542996020207916203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH3)) = N3.frac (1640527374558577782978666747652651513099166406170940720639056045272203202528) (8202050103233445027708089511811282218835299775438939899542996020207916203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8202050103233445027708089511811282218835299775438939899542996020207916203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8202050103233445027708089511811282218835299775438939899542996020207916203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1640527374558577782978666747652651513099166406170940720639056045272203202528 : Int) * 8202050103233445027708089511811282218835299775438939899542996020207916203125 = (1640527374558577782978666747652651513099166406170940720639056045272203202528 : Int) * 8202050103233445027708089511811282218835299775438939899542996020207916203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH3)) = q11EdgeS003G004082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P06LogY ^ 2) 2 3 q11EdgeS003G004082P06LogH3 q11EdgeS003G004082P06LogH2 q11EdgeS003G004082P06LogH3_exact hBridge32
theorem q11EdgeS003G004082P06LogH1_exact : hsum (q11EdgeS003G004082P06LogY ^ 2) 1 5 = q11EdgeS003G004082P06LogH1 := by
  have hBridge1 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hInt2 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21788381147 : Int) * (-21788381147 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 2177234874405 * 2177234874405 := rfl
  have hBridge6 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06LogY ^ 2) = (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) := pow_two q11EdgeS003G004082P06LogY
  have hBridge8 : (q11EdgeS003G004082P06LogY ^ 2) = N3.frac (474733553006945035609) (4740351698325356124104025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P06LogH1 = N3.frac (12960979525593437235218824496998888096653476147357107850003572617222294790263124693928548497642178927) (38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P06LogH2 = N3.frac (1640527374558577782978666747652651513099166406170940720639056045272203202528) (8202050103233445027708089511811282218835299775438939899542996020207916203125) := rfl
  have hInt19 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8202050103233445027708089511811282218835299775438939899542996020207916203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (474733553006945035609 : Int) * (1640527374558577782978666747652651513099166406170940720639056045272203202528 : Int) * (38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125 : Int) = (778813389329348958574173991675280777334185191261513254300433247584068243944658189323440798819552 : Int) * 4740351698325356124104025 * 8202050103233445027708089511811282218835299775438939899542996020207916203125 := rfl
  have hBridge23 : ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH2) = N3.frac (778813389329348958574173991675280777334185191261513254300433247584068243944658189323440798819552) (38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125 + (778813389329348958574173991675280777334185191261513254300433247584068243944658189323440798819552 : Int) * 3) * (38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125 : Int) = (12960979525593437235218824496998888096653476147357107850003572617222294790263124693928548497642178927 : Int) * 3 * 38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH2)) = N3.frac (12960979525593437235218824496998888096653476147357107850003572617222294790263124693928548497642178927) (38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12960979525593437235218824496998888096653476147357107850003572617222294790263124693928548497642178927 : Int) * 38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125 = (12960979525593437235218824496998888096653476147357107850003572617222294790263124693928548497642178927 : Int) * 38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH2)) = q11EdgeS003G004082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P06LogY ^ 2) 1 4 q11EdgeS003G004082P06LogH2 q11EdgeS003G004082P06LogH1 q11EdgeS003G004082P06LogH2_exact hBridge32
theorem q11EdgeS003G004082P06LogH0_exact : hsum (q11EdgeS003G004082P06LogY ^ 2) 0 6 = q11EdgeS003G004082P06LogH0 := by
  have hBridge1 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hInt2 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-21788381147 : Int) * (-21788381147 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 2177234874405 * 2177234874405 := rfl
  have hBridge6 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06LogY ^ 2) = (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) := pow_two q11EdgeS003G004082P06LogY
  have hBridge8 : (q11EdgeS003G004082P06LogY ^ 2) = N3.frac (474733553006945035609) (4740351698325356124104025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P06LogH0 = N3.frac (184313881382063333678982254914866768904880497192060702154211140237798522426124586542533339819011615652064524399797767241364668) (184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P06LogH1 = N3.frac (12960979525593437235218824496998888096653476147357107850003572617222294790263124693928548497642178927) (38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125) := rfl
  have hInt19 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (474733553006945035609 : Int) * (12960979525593437235218824496998888096653476147357107850003572617222294790263124693928548497642178927 : Int) * (184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125 : Int) = (6153011860635241356490695634399021228212490932700255995013414336524977239198829154817809943897424720094246016188364411543 : Int) * 4740351698325356124104025 * 38880602136612323658780750969021638447628425886497539010247816551924132166057540107217675170530078125 := rfl
  have hBridge23 : ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH1) = N3.frac (6153011860635241356490695634399021228212490932700255995013414336524977239198829154817809943897424720094246016188364411543) (184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125 + (6153011860635241356490695634399021228212490932700255995013414336524977239198829154817809943897424720094246016188364411543 : Int) * 1) * (184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125 : Int) = (184313881382063333678982254914866768904880497192060702154211140237798522426124586542533339819011615652064524399797767241364668 : Int) * 1 * 184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH1)) = N3.frac (184313881382063333678982254914866768904880497192060702154211140237798522426124586542533339819011615652064524399797767241364668) (184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (184313881382063333678982254914866768904880497192060702154211140237798522426124586542533339819011615652064524399797767241364668 : Int) * 184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125 = (184313881382063333678982254914866768904880497192060702154211140237798522426124586542533339819011615652064524399797767241364668 : Int) * 184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P06LogY ^ 2) * q11EdgeS003G004082P06LogH1)) = q11EdgeS003G004082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P06LogY ^ 2) 0 5 q11EdgeS003G004082P06LogH1 q11EdgeS003G004082P06LogH0 q11EdgeS003G004082P06LogH1_exact hBridge32
theorem q11EdgeS003G004082P06LogP0_exact : (q11EdgeS003G004082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P06LogP0 := by
  have hBridge1 : q11EdgeS003G004082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082P06LogP1_exact : (q11EdgeS003G004082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P06LogP1 := by
  have hBridge1 : q11EdgeS003G004082P06LogP1 = N3.frac (474733553006945035609) (4740351698325356124104025) := rfl
  have hBridge2 : q11EdgeS003G004082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hInt4 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21788381147 : Int) * (-21788381147 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 2177234874405 * 2177234874405 := rfl
  have hBridge8 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P06LogY ^ 2) = (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) := pow_two q11EdgeS003G004082P06LogY
  have hBridge10 : (q11EdgeS003G004082P06LogY ^ 2) = N3.frac (474733553006945035609) (4740351698325356124104025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (474733553006945035609 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 1 * 4740351698325356124104025 := rfl
  have hBridge15 : (q11EdgeS003G004082P06LogP0 * (q11EdgeS003G004082P06LogY ^ 2)) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (474733553006945035609 : Int) * 4740351698325356124104025 = (474733553006945035609 : Int) * 4740351698325356124104025 := rfl
  have hBridge19 : (q11EdgeS003G004082P06LogP0 * (q11EdgeS003G004082P06LogY ^ 2)) = q11EdgeS003G004082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P06LogY ^ 2) 0 q11EdgeS003G004082P06LogP0 q11EdgeS003G004082P06LogP1 q11EdgeS003G004082P06LogP0_exact hBridge19
theorem q11EdgeS003G004082P06LogP2_exact : (q11EdgeS003G004082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P06LogP2 := by
  have hBridge1 : q11EdgeS003G004082P06LogP2 = N3.frac (225371946350597891860792411073610278000881) (22470934223816088114808283882260893717609021200625) := rfl
  have hBridge2 : q11EdgeS003G004082P06LogP1 = N3.frac (474733553006945035609) (4740351698325356124104025) := rfl
  have hBridge3 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hInt4 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21788381147 : Int) * (-21788381147 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 2177234874405 * 2177234874405 := rfl
  have hBridge8 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P06LogY ^ 2) = (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) := pow_two q11EdgeS003G004082P06LogY
  have hBridge10 : (q11EdgeS003G004082P06LogY ^ 2) = N3.frac (474733553006945035609) (4740351698325356124104025) := hBridge9.trans hBridge8
  have hInt11 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22470934223816088114808283882260893717609021200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (474733553006945035609 : Int) * (474733553006945035609 : Int) * (22470934223816088114808283882260893717609021200625 : Int) = (225371946350597891860792411073610278000881 : Int) * 4740351698325356124104025 * 4740351698325356124104025 := rfl
  have hBridge15 : (q11EdgeS003G004082P06LogP1 * (q11EdgeS003G004082P06LogY ^ 2)) = N3.frac (225371946350597891860792411073610278000881) (22470934223816088114808283882260893717609021200625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22470934223816088114808283882260893717609021200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22470934223816088114808283882260893717609021200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (225371946350597891860792411073610278000881 : Int) * 22470934223816088114808283882260893717609021200625 = (225371946350597891860792411073610278000881 : Int) * 22470934223816088114808283882260893717609021200625 := rfl
  have hBridge19 : (q11EdgeS003G004082P06LogP1 * (q11EdgeS003G004082P06LogY ^ 2)) = q11EdgeS003G004082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P06LogY ^ 2) 1 q11EdgeS003G004082P06LogP1 q11EdgeS003G004082P06LogP2 q11EdgeS003G004082P06LogP1_exact hBridge19
theorem q11EdgeS003G004082P06LogP3_exact : (q11EdgeS003G004082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P06LogP3 := by
  have hBridge1 : q11EdgeS003G004082P06LogP3 = N3.frac (106991624839109937070058302661825086378539163561097507878371529) (106520131210823961398806357296250418426432464616090128565493454807895015625) := rfl
  have hBridge2 : q11EdgeS003G004082P06LogP2 = N3.frac (225371946350597891860792411073610278000881) (22470934223816088114808283882260893717609021200625) := rfl
  have hBridge3 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hInt4 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21788381147 : Int) * (-21788381147 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 2177234874405 * 2177234874405 := rfl
  have hBridge8 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P06LogY ^ 2) = (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) := pow_two q11EdgeS003G004082P06LogY
  have hBridge10 : (q11EdgeS003G004082P06LogY ^ 2) = N3.frac (474733553006945035609) (4740351698325356124104025) := hBridge9.trans hBridge8
  have hInt11 : (22470934223816088114808283882260893717609021200625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (106520131210823961398806357296250418426432464616090128565493454807895015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (225371946350597891860792411073610278000881 : Int) * (474733553006945035609 : Int) * (106520131210823961398806357296250418426432464616090128565493454807895015625 : Int) = (106991624839109937070058302661825086378539163561097507878371529 : Int) * 22470934223816088114808283882260893717609021200625 * 4740351698325356124104025 := rfl
  have hBridge15 : (q11EdgeS003G004082P06LogP2 * (q11EdgeS003G004082P06LogY ^ 2)) = N3.frac (106991624839109937070058302661825086378539163561097507878371529) (106520131210823961398806357296250418426432464616090128565493454807895015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (106520131210823961398806357296250418426432464616090128565493454807895015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (106520131210823961398806357296250418426432464616090128565493454807895015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (106991624839109937070058302661825086378539163561097507878371529 : Int) * 106520131210823961398806357296250418426432464616090128565493454807895015625 = (106991624839109937070058302661825086378539163561097507878371529 : Int) * 106520131210823961398806357296250418426432464616090128565493454807895015625 := rfl
  have hBridge19 : (q11EdgeS003G004082P06LogP2 * (q11EdgeS003G004082P06LogY ^ 2)) = q11EdgeS003G004082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P06LogY ^ 2) 2 q11EdgeS003G004082P06LogP2 q11EdgeS003G004082P06LogP3 q11EdgeS003G004082P06LogP2_exact hBridge19
theorem q11EdgeS003G004082P06LogP4_exact : (q11EdgeS003G004082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P06LogP4 := by
  have hBridge1 : q11EdgeS003G004082P06LogP4 = N3.frac (50792514201856774427247575348614884760708274776836407838877705255548985309836776161) (504942884891069138425724038558722577241927608915552454678543072102910807351396624769060716500390625) := rfl
  have hBridge2 : q11EdgeS003G004082P06LogP3 = N3.frac (106991624839109937070058302661825086378539163561097507878371529) (106520131210823961398806357296250418426432464616090128565493454807895015625) := rfl
  have hBridge3 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hInt4 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21788381147 : Int) * (-21788381147 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 2177234874405 * 2177234874405 := rfl
  have hBridge8 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P06LogY ^ 2) = (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) := pow_two q11EdgeS003G004082P06LogY
  have hBridge10 : (q11EdgeS003G004082P06LogY ^ 2) = N3.frac (474733553006945035609) (4740351698325356124104025) := hBridge9.trans hBridge8
  have hInt11 : (106520131210823961398806357296250418426432464616090128565493454807895015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (504942884891069138425724038558722577241927608915552454678543072102910807351396624769060716500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (106991624839109937070058302661825086378539163561097507878371529 : Int) * (474733553006945035609 : Int) * (504942884891069138425724038558722577241927608915552454678543072102910807351396624769060716500390625 : Int) = (50792514201856774427247575348614884760708274776836407838877705255548985309836776161 : Int) * 106520131210823961398806357296250418426432464616090128565493454807895015625 * 4740351698325356124104025 := rfl
  have hBridge15 : (q11EdgeS003G004082P06LogP3 * (q11EdgeS003G004082P06LogY ^ 2)) = N3.frac (50792514201856774427247575348614884760708274776836407838877705255548985309836776161) (504942884891069138425724038558722577241927608915552454678543072102910807351396624769060716500390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (504942884891069138425724038558722577241927608915552454678543072102910807351396624769060716500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (504942884891069138425724038558722577241927608915552454678543072102910807351396624769060716500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50792514201856774427247575348614884760708274776836407838877705255548985309836776161 : Int) * 504942884891069138425724038558722577241927608915552454678543072102910807351396624769060716500390625 = (50792514201856774427247575348614884760708274776836407838877705255548985309836776161 : Int) * 504942884891069138425724038558722577241927608915552454678543072102910807351396624769060716500390625 := rfl
  have hBridge19 : (q11EdgeS003G004082P06LogP3 * (q11EdgeS003G004082P06LogY ^ 2)) = q11EdgeS003G004082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P06LogY ^ 2) 3 q11EdgeS003G004082P06LogP3 q11EdgeS003G004082P06LogP4 q11EdgeS003G004082P06LogP3_exact hBridge19
theorem q11EdgeS003G004082P06LogP5_exact : (q11EdgeS003G004082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P06LogP5 := by
  have hBridge1 : q11EdgeS003G004082P06LogP5 = N3.frac (24112910733203181540769314968198272861791635044798380405493549929262195159279612744797864341415907317049) (2393606861950684395293841093756264543943536164949714310366443205499506460375134905368552233883996340614862729269890634765625) := rfl
  have hBridge2 : q11EdgeS003G004082P06LogP4 = N3.frac (50792514201856774427247575348614884760708274776836407838877705255548985309836776161) (504942884891069138425724038558722577241927608915552454678543072102910807351396624769060716500390625) := rfl
  have hBridge3 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hInt4 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21788381147 : Int) * (-21788381147 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 2177234874405 * 2177234874405 := rfl
  have hBridge8 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P06LogY ^ 2) = (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) := pow_two q11EdgeS003G004082P06LogY
  have hBridge10 : (q11EdgeS003G004082P06LogY ^ 2) = N3.frac (474733553006945035609) (4740351698325356124104025) := hBridge9.trans hBridge8
  have hInt11 : (504942884891069138425724038558722577241927608915552454678543072102910807351396624769060716500390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2393606861950684395293841093756264543943536164949714310366443205499506460375134905368552233883996340614862729269890634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50792514201856774427247575348614884760708274776836407838877705255548985309836776161 : Int) * (474733553006945035609 : Int) * (2393606861950684395293841093756264543943536164949714310366443205499506460375134905368552233883996340614862729269890634765625 : Int) = (24112910733203181540769314968198272861791635044798380405493549929262195159279612744797864341415907317049 : Int) * 504942884891069138425724038558722577241927608915552454678543072102910807351396624769060716500390625 * 4740351698325356124104025 := rfl
  have hBridge15 : (q11EdgeS003G004082P06LogP4 * (q11EdgeS003G004082P06LogY ^ 2)) = N3.frac (24112910733203181540769314968198272861791635044798380405493549929262195159279612744797864341415907317049) (2393606861950684395293841093756264543943536164949714310366443205499506460375134905368552233883996340614862729269890634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2393606861950684395293841093756264543943536164949714310366443205499506460375134905368552233883996340614862729269890634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2393606861950684395293841093756264543943536164949714310366443205499506460375134905368552233883996340614862729269890634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24112910733203181540769314968198272861791635044798380405493549929262195159279612744797864341415907317049 : Int) * 2393606861950684395293841093756264543943536164949714310366443205499506460375134905368552233883996340614862729269890634765625 = (24112910733203181540769314968198272861791635044798380405493549929262195159279612744797864341415907317049 : Int) * 2393606861950684395293841093756264543943536164949714310366443205499506460375134905368552233883996340614862729269890634765625 := rfl
  have hBridge19 : (q11EdgeS003G004082P06LogP4 * (q11EdgeS003G004082P06LogY ^ 2)) = q11EdgeS003G004082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P06LogY ^ 2) 4 q11EdgeS003G004082P06LogP4 q11EdgeS003G004082P06LogP5 q11EdgeS003G004082P06LogP4_exact hBridge19
theorem q11EdgeS003G004082P06LogP6_exact : (q11EdgeS003G004082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P06LogP6 := by
  have hBridge1 : q11EdgeS003G004082P06LogP6 = N3.frac (11447207785712846467432165642661582461850494558093890539469990738643221140022756855280676742912730128699654054892948957797841) (11346538353171153016726335545544193752576837928157878336426058103897201399744564625955585536022037543098453063873858604505302363024793771718994140625) := rfl
  have hBridge2 : q11EdgeS003G004082P06LogP5 = N3.frac (24112910733203181540769314968198272861791635044798380405493549929262195159279612744797864341415907317049) (2393606861950684395293841093756264543943536164949714310366443205499506460375134905368552233883996340614862729269890634765625) := rfl
  have hBridge3 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hInt4 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-21788381147 : Int) * (-21788381147 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 2177234874405 * 2177234874405 := rfl
  have hBridge8 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P06LogY ^ 2) = (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) := pow_two q11EdgeS003G004082P06LogY
  have hBridge10 : (q11EdgeS003G004082P06LogY ^ 2) = N3.frac (474733553006945035609) (4740351698325356124104025) := hBridge9.trans hBridge8
  have hInt11 : (2393606861950684395293841093756264543943536164949714310366443205499506460375134905368552233883996340614862729269890634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11346538353171153016726335545544193752576837928157878336426058103897201399744564625955585536022037543098453063873858604505302363024793771718994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24112910733203181540769314968198272861791635044798380405493549929262195159279612744797864341415907317049 : Int) * (474733553006945035609 : Int) * (11346538353171153016726335545544193752576837928157878336426058103897201399744564625955585536022037543098453063873858604505302363024793771718994140625 : Int) = (11447207785712846467432165642661582461850494558093890539469990738643221140022756855280676742912730128699654054892948957797841 : Int) * 2393606861950684395293841093756264543943536164949714310366443205499506460375134905368552233883996340614862729269890634765625 * 4740351698325356124104025 := rfl
  have hBridge15 : (q11EdgeS003G004082P06LogP5 * (q11EdgeS003G004082P06LogY ^ 2)) = N3.frac (11447207785712846467432165642661582461850494558093890539469990738643221140022756855280676742912730128699654054892948957797841) (11346538353171153016726335545544193752576837928157878336426058103897201399744564625955585536022037543098453063873858604505302363024793771718994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11346538353171153016726335545544193752576837928157878336426058103897201399744564625955585536022037543098453063873858604505302363024793771718994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11346538353171153016726335545544193752576837928157878336426058103897201399744564625955585536022037543098453063873858604505302363024793771718994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11447207785712846467432165642661582461850494558093890539469990738643221140022756855280676742912730128699654054892948957797841 : Int) * 11346538353171153016726335545544193752576837928157878336426058103897201399744564625955585536022037543098453063873858604505302363024793771718994140625 = (11447207785712846467432165642661582461850494558093890539469990738643221140022756855280676742912730128699654054892948957797841 : Int) * 11346538353171153016726335545544193752576837928157878336426058103897201399744564625955585536022037543098453063873858604505302363024793771718994140625 := rfl
  have hBridge19 : (q11EdgeS003G004082P06LogP5 * (q11EdgeS003G004082P06LogY ^ 2)) = q11EdgeS003G004082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P06LogY ^ 2) 5 q11EdgeS003G004082P06LogP5 q11EdgeS003G004082P06LogP6 q11EdgeS003G004082P06LogP5_exact hBridge19
def q11EdgeS003G004082P06LogPositive : QI := ⟨((92514528089 : Rat) / 137438953472), ((370058112357 : Rat) / 549755813888)⟩
theorem q11EdgeS003G004082P06LogPositive_exact : logPos q11EdgeS003G004082P06LogArgument q11EdgeS003G004082P06LogK = q11EdgeS003G004082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082P06LogArgument q11EdgeS003G004082P06LogK q11EdgeS003G004082P06LogDown q11EdgeS003G004082P06LogUp q11EdgeS003G004082P06LogY q11EdgeS003G004082P06LogH0 q11EdgeS003G004082P06LogP6 q11EdgeS003G004082P06LogPositive
    q11EdgeS003G004082P06LogDown_exact q11EdgeS003G004082P06LogUp_exact q11EdgeS003G004082P06LogY_exact q11EdgeS003G004082P06LogH0_exact q11EdgeS003G004082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P06LogDown = N3.frac (1077723246629) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082P06LogUp = N3.frac (538861623315) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G004082P06LogY = N3.frac (-21788381147) (2177234874405) := rfl
  have hBridge7 : q11EdgeS003G004082P06LogH0 = N3.frac (184313881382063333678982254914866768904880497192060702154211140237798522426124586542533339819011615652064524399797767241364668) (184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125) := rfl
  have hBridge8 : q11EdgeS003G004082P06LogP6 = N3.frac (11447207785712846467432165642661582461850494558093890539469990738643221140022756855280676742912730128699654054892948957797841) (11346538353171153016726335545544193752576837928157878336426058103897201399744564625955585536022037543098453063873858604505302363024793771718994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1077723246629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1077723246628 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2177234874405 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2177234874404 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-21788381147 : Int) * 1 < (0 : Int) * 2177234874405 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21788381146 rfl
  have hBridge16 : q11EdgeS003G004082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G004082P06LogY) = N3.frac (21788381147) (2177234874405) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-21788381147) (2177234874405))
  have hInt18 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (401281213829969127477236220486252531729144186543951728174691190478025833622914407525377416504637081765852179622544930721965638058447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-21788381147 : Int) * (184313881382063333678982254914866768904880497192060702154211140237798522426124586542533339819011615652064524399797767241364668 : Int) * (401281213829969127477236220486252531729144186543951728174691190478025833622914407525377416504637081765852179622544930721965638058447265625 : Int) = (-4015901098235343043491107113134631197623904061307481840896396294614622422813829641696503334931497078647452795060075162374444130803114196 : Int) * 2177234874405 * 184307728370202698437625764219232369883652284701128001898216126823461997448885387713378522009067718227344430153781578876953125 := rfl
  have hBridge22 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogH0) = N3.frac (-4015901098235343043491107113134631197623904061307481840896396294614622422813829641696503334931497078647452795060075162374444130803114196) (401281213829969127477236220486252531729144186543951728174691190478025833622914407525377416504637081765852179622544930721965638058447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (401281213829969127477236220486252531729144186543951728174691190478025833622914407525377416504637081765852179622544930721965638058447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (401281213829969127477236220486252531729144186543951728174691190478025833622914407525377416504637081765852179622544930721965638058447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4015901098235343043491107113134631197623904061307481840896396294614622422813829641696503334931497078647452795060075162374444130803114196 : Int) * (401281213829969127477236220486252531729144186543951728174691190478025833622914407525377416504637081765852179622544930721965638058447265625 : Int) = (-8031802196470686086982214226269262395247808122614963681792792589229244845627659283393006669862994157294905590120150324748888261606228392 : Int) * 1 * 401281213829969127477236220486252531729144186543951728174691190478025833622914407525377416504637081765852179622544930721965638058447265625 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogH0)) = N3.frac (-8031802196470686086982214226269262395247808122614963681792792589229244845627659283393006669862994157294905590120150324748888261606228392) (401281213829969127477236220486252531729144186543951728174691190478025833622914407525377416504637081765852179622544930721965638058447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11346538353171153016726335545544193752576837928157878336426058103897201399744564625955585536022037543098453063873858604505302363024793771718994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24704079006298110871841200035758799842268617371624858652819858952407855730603847362473815077629175513460155231073187981542830557516836583469630448716602783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21788381147 : Int) * (11447207785712846467432165642661582461850494558093890539469990738643221140022756855280676742912730128699654054892948957797841 : Int) * (24704079006298110871841200035758799842268617371624858652819858952407855730603847362473815077629175513460155231073187981542830557516836583469630448716602783203125 : Int) = (249416126304017399926704547389948762212969162362199020886069605582118563846623682616562504538681095002458426035051632175315777481703627 : Int) * 2177234874405 * 11346538353171153016726335545544193752576837928157878336426058103897201399744564625955585536022037543098453063873858604505302363024793771718994140625 := rfl
  have hBridge32 : ((-q11EdgeS003G004082P06LogY) * q11EdgeS003G004082P06LogP6) = N3.frac (249416126304017399926704547389948762212969162362199020886069605582118563846623682616562504538681095002458426035051632175315777481703627) (24704079006298110871841200035758799842268617371624858652819858952407855730603847362473815077629175513460155231073187981542830557516836583469630448716602783203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2177234874405 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-21788381147 : Int) * (-21788381147 : Int) * (4740351698325356124104025 : Int) = (474733553006945035609 : Int) * 2177234874405 * 2177234874405 := rfl
  have hBridge37 : (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) = N3.frac (474733553006945035609) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G004082P06LogY ^ 2) = (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogY) := pow_two q11EdgeS003G004082P06LogY
  have hBridge39 : (q11EdgeS003G004082P06LogY ^ 2) = N3.frac (474733553006945035609) (4740351698325356124104025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4740351698325356124104025 - (474733553006945035609 : Int) * 1) * (4740351698325356124104025 : Int) = (4739876964772349179068416 : Int) * 1 * 4740351698325356124104025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G004082P06LogY ^ 2)) = N3.frac (4739876964772349179068416) (4740351698325356124104025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (24704079006298110871841200035758799842268617371624858652819858952407855730603847362473815077629175513460155231073187981542830557516836583469630448716602783203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4740351698325356124104025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (24701604958812442808281630553207716334243536807307259557971865388291892311236158511693997604789671226622089729149142648531772292046414957735759262515200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4739876964772349179068416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (249416126304017399926704547389948762212969162362199020886069605582118563846623682616562504538681095002458426035051632175315777481703627 : Int) * 4740351698325356124104025 * (24701604958812442808281630553207716334243536807307259557971865388291892311236158511693997604789671226622089729149142648531772292046414957735759262515200000000000 : Int) = (249416126304017399926704547389948762212969162362199020886069605582118563846623682616562504538681095002458426035051632175315777481703627 : Int) * 24704079006298110871841200035758799842268617371624858652819858952407855730603847362473815077629175513460155231073187981542830557516836583469630448716602783203125 * (4739876964772349179068416 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G004082P06LogY) * q11EdgeS003G004082P06LogP6) / ((1 : Rat) - (q11EdgeS003G004082P06LogY ^ 2))) = N3.frac (249416126304017399926704547389948762212969162362199020886069605582118563846623682616562504538681095002458426035051632175315777481703627) (24701604958812442808281630553207716334243536807307259557971865388291892311236158511693997604789671226622089729149142648531772292046414957735759262515200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24701604958812442808281630553207716334243536807307259557971865388291892311236158511693997604789671226622089729149142648531772292046414957735759262515200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12350802479406221404140815276603858167121768403653629778985932694145946155618079255846998802394835613311044864574571324265886146023207478867879631257600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (249416126304017399926704547389948762212969162362199020886069605582118563846623682616562504538681095002458426035051632175315777481703627 : Int) * (12350802479406221404140815276603858167121768403653629778985932694145946155618079255846998802394835613311044864574571324265886146023207478867879631257600000000000 : Int) = (249416126304017399926704547389948762212969162362199020886069605582118563846623682616562504538681095002458426035051632175315777481703627 : Int) * 1 * 24701604958812442808281630553207716334243536807307259557971865388291892311236158511693997604789671226622089729149142648531772292046414957735759262515200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G004082P06LogY) * q11EdgeS003G004082P06LogP6) / ((1 : Rat) - (q11EdgeS003G004082P06LogY ^ 2)))) = N3.frac (249416126304017399926704547389948762212969162362199020886069605582118563846623682616562504538681095002458426035051632175315777481703627) (12350802479406221404140815276603858167121768403653629778985932694145946155618079255846998802394835613311044864574571324265886146023207478867879631257600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS003G004082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G004082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS003G004082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G004082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((538861623315 : Int) * 1099511627776 - (1077723246629 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G004082P06LogUp - q11EdgeS003G004082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077723246629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1077723246629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1077723246629 : Int) = (1 : Int) * 1099511627776 * (1077723246629 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G004082P06LogUp - q11EdgeS003G004082P06LogDown) / q11EdgeS003G004082P06LogDown) = N3.frac (1) (1077723246629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (401281213829969127477236220486252531729144186543951728174691190478025833622914407525377416504637081765852179622544930721965638058447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12350802479406221404140815276603858167121768403653629778985932694145946155618079255846998802394835613311044864574571324265886146023207478867879631257600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (190202358182855809623768555259699415773675233416265898596383363489847570796518420540043781556880468444990090914448398393694646648757395174565346321367040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-8031802196470686086982214226269262395247808122614963681792792589229244845627659283393006669862994157294905590120150324748888261606228392 : Int) * 12350802479406221404140815276603858167121768403653629778985932694145946155618079255846998802394835613311044864574571324265886146023207478867879631257600000000000 - (249416126304017399926704547389948762212969162362199020886069605582118563846623682616562504538681095002458426035051632175315777481703627 : Int) * 401281213829969127477236220486252531729144186543951728174691190478025833622914407525377416504637081765852179622544930721965638058447265625) * (190202358182855809623768555259699415773675233416265898596383363489847570796518420540043781556880468444990090914448398393694646648757395174565346321367040000000000 : Int) = (-3806975421665936291784637077481138551177429771678470781022013718543292189721752201040973212201957039561866203598488927506030180992502442674724454578347407202563 : Int) * 401281213829969127477236220486252531729144186543951728174691190478025833622914407525377416504637081765852179622544930721965638058447265625 * 12350802479406221404140815276603858167121768403653629778985932694145946155618079255846998802394835613311044864574571324265886146023207478867879631257600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P06LogY) * q11EdgeS003G004082P06LogP6) / ((1 : Rat) - (q11EdgeS003G004082P06LogY ^ 2))))) = N3.frac (-3806975421665936291784637077481138551177429771678470781022013718543292189721752201040973212201957039561866203598488927506030180992502442674724454578347407202563) (190202358182855809623768555259699415773675233416265898596383363489847570796518420540043781556880468444990090914448398393694646648757395174565346321367040000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G004082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (190202358182855809623768555259699415773675233416265898596383363489847570796518420540043781556880468444990090914448398393694646648757395174565346321367040000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9287224520647256329285573987290010535823986006653608329901531420402713417798751002931825271332054123290531782932050702817121418396357186258073550848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3806975421665936291784637077481138551177429771678470781022013718543292189721752201040973212201957039561866203598488927506030180992502442674724454578347407202563 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 190202358182855809623768555259699415773675233416265898596383363489847570796518420540043781556880468444990090914448398393694646648757395174565346321367040000000000) * (9287224520647256329285573987290010535823986006653608329901531420402713417798751002931825271332054123290531782932050702817121418396357186258073550848000000000000000000000 : Int) = (6251526019952803261723127742086465291625025813596323827137098605159030205283653504988611874322299451306454703633248094491685197223025938782997794599097933991614596251241 : Int) * 190202358182855809623768555259699415773675233416265898596383363489847570796518420540043781556880468444990090914448398393694646648757395174565346321367040000000000 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P06LogY) * q11EdgeS003G004082P06LogP6) / ((1 : Rat) - (q11EdgeS003G004082P06LogY ^ 2))))) + ((q11EdgeS003G004082P06LogK : Rat) * L2.lo)) = N3.frac (6251526019952803261723127742086465291625025813596323827137098605159030205283653504988611874322299451306454703633248094491685197223025938782997794599097933991614596251241) (9287224520647256329285573987290010535823986006653608329901531420402713417798751002931825271332054123290531782932050702817121418396357186258073550848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (401281213829969127477236220486252531729144186543951728174691190478025833622914407525377416504637081765852179622544930721965638058447265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12350802479406221404140815276603858167121768403653629778985932694145946155618079255846998802394835613311044864574571324265886146023207478867879631257600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (317003930304759682706280925432832359622792055693776497660638939149745951327530700900072969261467447408316818190747330656157744414595658624275577202278400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-8031802196470686086982214226269262395247808122614963681792792589229244845627659283393006669862994157294905590120150324748888261606228392 : Int) * 12350802479406221404140815276603858167121768403653629778985932694145946155618079255846998802394835613311044864574571324265886146023207478867879631257600000000000 + (249416126304017399926704547389948762212969162362199020886069605582118563846623682616562504538681095002458426035051632175315777481703627 : Int) * 401281213829969127477236220486252531729144186543951728174691190478025833622914407525377416504637081765852179622544930721965638058447265625) * (317003930304759682706280925432832359622792055693776497660638939149745951327530700900072969261467447408316818190747330656157744414595658624275577202278400000000000 : Int) = (-6344959036109893819641048992440747312402520048630685284333562598488485723319848183495202138250317605920736022455581893547173508788300938474089091420668284551419 : Int) * 401281213829969127477236220486252531729144186543951728174691190478025833622914407525377416504637081765852179622544930721965638058447265625 * 12350802479406221404140815276603858167121768403653629778985932694145946155618079255846998802394835613311044864574571324265886146023207478867879631257600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P06LogY) * q11EdgeS003G004082P06LogP6) / ((1 : Rat) - (q11EdgeS003G004082P06LogY ^ 2))))) = N3.frac (-6344959036109893819641048992440747312402520048630685284333562598488485723319848183495202138250317605920736022455581893547173508788300938474089091420668284551419) (317003930304759682706280925432832359622792055693776497660638939149745951327530700900072969261467447408316818190747330656157744414595658624275577202278400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (317003930304759682706280925432832359622792055693776497660638939149745951327530700900072969261467447408316818190747330656157744414595658624275577202278400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1077723246629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (317003930304759682706280925432832359622792055693776497660638939149745951327530700900072969261467447408316818190747330656157744414595658624275577202278400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6344959036109893819641048992440747312402520048630685284333562598488485723319848183495202138250317605920736022455581893547173508788300938474089091420668284551419 : Int) * 1077723246629 + (1 : Int) * 317003930304759682706280925432832359622792055693776497660638939149745951327530700900072969261467447408316818190747330656157744414595658624275577202278400000000000) * (317003930304759682706280925432832359622792055693776497660638939149745951327530700900072969261467447408316818190747330656157744414595658624275577202278400000000000 : Int) = (-6344959035815751579231636673344532348954183009036210342675997424879870395234100546238062157189417374420893991772580201208118899424430545420767885251068284551419 : Int) * 317003930304759682706280925432832359622792055693776497660638939149745951327530700900072969261467447408316818190747330656157744414595658624275577202278400000000000 * 1077723246629 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P06LogY) * q11EdgeS003G004082P06LogP6) / ((1 : Rat) - (q11EdgeS003G004082P06LogY ^ 2))))) + ((q11EdgeS003G004082P06LogUp - q11EdgeS003G004082P06LogDown) / q11EdgeS003G004082P06LogDown)) = N3.frac (-6344959035815751579231636673344532348954183009036210342675997424879870395234100546238062157189417374420893991772580201208118899424430545420767885251068284551419) (317003930304759682706280925432832359622792055693776497660638939149745951327530700900072969261467447408316818190747330656157744414595658624275577202278400000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G004082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (317003930304759682706280925432832359622792055693776497660638939149745951327530700900072969261467447408316818190747330656157744414595658624275577202278400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (3095741506882418776428524662430003511941328668884536109967177140134237805932917000977275090444018041096843927644016900939040472798785728752691183616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6344959035815751579231636673344532348954183009036210342675997424879870395234100546238062157189417374420893991772580201208118899424430545420767885251068284551419 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 317003930304759682706280925432832359622792055693776497660638939149745951327530700900072969261467447408316818190747330656157744414595658624275577202278400000000000) * (3095741506882418776428524662430003511941328668884536109967177140134237805932917000977275090444018041096843927644016900939040472798785728752691183616000000000000000000000 : Int) = (2083842006653806903393969947747201890037584915103664647964809080903134349859812809553300043535246057913502049487316768398695666851885803061389212295995923173739320923613 : Int) * 317003930304759682706280925432832359622792055693776497660638939149745951327530700900072969261467447408316818190747330656157744414595658624275577202278400000000000 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P06LogY) * q11EdgeS003G004082P06LogP6) / ((1 : Rat) - (q11EdgeS003G004082P06LogY ^ 2))))) + ((q11EdgeS003G004082P06LogUp - q11EdgeS003G004082P06LogDown) / q11EdgeS003G004082P06LogDown)) + ((q11EdgeS003G004082P06LogK : Rat) * L2.hi)) = N3.frac (2083842006653806903393969947747201890037584915103664647964809080903134349859812809553300043535246057913502049487316768398695666851885803061389212295995923173739320923613) (3095741506882418776428524662430003511941328668884536109967177140134237805932917000977275090444018041096843927644016900939040472798785728752691183616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9287224520647256329285573987290010535823986006653608329901531420402713417798751002931825271332054123290531782932050702817121418396357186258073550848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (740116224712 : Int) * 9287224520647256329285573987290010535823986006653608329901531420402713417798751002931825271332054123290531782932050702817121418396357186258073550848000000000000000000000 ≤ (6251526019952803261723127742086465291625025813596323827137098605159030205283653504988611874322299451306454703633248094491685197223025938782997794599097933991614596251241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8164119899692194730437685688005919145327253906088471700521226894903363395570214945278865479430287088888629495428883357226378912768030989030144588582765858643019370070016 rfl
  have hInt115 : (6251526019952803261723127742086465291625025813596323827137098605159030205283653504988611874322299451306454703633248094491685197223025938782997794599097933991614596251241 : Int) * 1099511627776 < ((740116224712 : Int)+1) * 9287224520647256329285573987290010535823986006653608329901531420402713417798751002931825271332054123290531782932050702817121418396357186258073550848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1123104620955061598847888299284091390496732100565136629380304525499350022228536057652959791901767034401902287503167345590742505628326197227928962265234141356980629929983 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P06LogY) * q11EdgeS003G004082P06LogP6) / ((1 : Rat) - (q11EdgeS003G004082P06LogY ^ 2))))) + ((q11EdgeS003G004082P06LogK : Rat) * L2.lo))) = N3.frac (740116224712) 1099511627776 := root129_rdn_cert (740116224712 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (3095741506882418776428524662430003511941328668884536109967177140134237805932917000977275090444018041096843927644016900939040472798785728752691183616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((740116224714 : Int)-1) * 3095741506882418776428524662430003511941328668884536109967177140134237805932917000977275090444018041096843927644016900939040472798785728752691183616000000000000000000000 < (2083842006653806903393969947747201890037584915103664647964809080903134349859812809553300043535246057913502049487316768398695666851885803061389212295995923173739320923613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2783960053745409628244666387181159853516586251383082807003486233955375939729842854487803314103995293243040963221130335006902364228763610823511913609960805418585385074687 rfl
  have hInt119 : (2083842006653806903393969947747201890037584915103664647964809080903134349859812809553300043535246057913502049487316768398695666851885803061389212295995923173739320923613 : Int) * 1099511627776 ≤ (740116224714 : Int) * 3095741506882418776428524662430003511941328668884536109967177140134237805932917000977275090444018041096843927644016900939040472798785728752691183616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311781453137009148183858275248843658424742417501453302963690906178861866203074146489471776340022747853802964422886565932138108570022117929179270006039194581414614925312 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P06LogY) * q11EdgeS003G004082P06LogP6) / ((1 : Rat) - (q11EdgeS003G004082P06LogY ^ 2))))) + ((q11EdgeS003G004082P06LogUp - q11EdgeS003G004082P06LogDown) / q11EdgeS003G004082P06LogDown)) + ((q11EdgeS003G004082P06LogK : Rat) * L2.hi))) = N3.frac (740116224714) 1099511627776 := root129_rup_cert (740116224714 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G004082P06LogPositive.lo = N3.frac (92514528089) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G004082P06LogPositive.hi = N3.frac (370058112357) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (740116224712 : Int) * 137438953472 = (92514528089 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P06LogY) * q11EdgeS003G004082P06LogP6) / ((1 : Rat) - (q11EdgeS003G004082P06LogY ^ 2))))) + ((q11EdgeS003G004082P06LogK : Rat) * L2.lo))) = q11EdgeS003G004082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (740116224714 : Int) * 549755813888 = (370058112357 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G004082P06LogY * q11EdgeS003G004082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P06LogY) * q11EdgeS003G004082P06LogP6) / ((1 : Rat) - (q11EdgeS003G004082P06LogY ^ 2))))) + ((q11EdgeS003G004082P06LogUp - q11EdgeS003G004082P06LogDown) / q11EdgeS003G004082P06LogDown)) + ((q11EdgeS003G004082P06LogK : Rat) * L2.hi))) = q11EdgeS003G004082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G004082P06LogValue : QI := ⟨((92514528089 : Rat) / 137438953472), ((370058112357 : Rat) / 549755813888)⟩
theorem q11EdgeS003G004082P06LogValue_exact : logI q11EdgeS003G004082P06LogArgument = q11EdgeS003G004082P06LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082P06LogArgument q11EdgeS003G004082P06LogK q11EdgeS003G004082P06LogPositive q11EdgeS003G004082P06LogValue q11EdgeS003G004082P06LogK_exact q11EdgeS003G004082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P06LogArgument = N3.frac (3119533485091617119519847187754712239360481) (1591300619533030512853638941169162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt7 : (0 : Int) * 1591300619533030512853638941169162025000000 < (3119533485091617119519847187754712239360481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3119533485091617119519847187754712239360480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P06LogPositive.lo = N3.frac (92514528089) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G004082P06LogPositive.hi = N3.frac (370058112357) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G004082P06LogValue.lo = N3.frac (92514528089) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G004082P06LogValue.hi = N3.frac (370058112357) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (92514528089 : Int) * 137438953472 = (92514528089 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G004082P06LogPositive.lo = q11EdgeS003G004082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (370058112357 : Int) * 549755813888 = (370058112357 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G004082P06LogPositive.hi = q11EdgeS003G004082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082P06AtanMagnitude : Rat := ((581603304884025121147 : Rat) / 91391615725000000000)
def q11EdgeS003G004082P06AtanReduced : Rat := ((91391615725000000000 : Rat) / 581603304884025121147)
def q11EdgeS003G004082P06AtanRatio : Rat := ((-216036841984025121147 : Rat) / 2417804835261100484588)
def q11EdgeS003G004082P06AtanDown : Rat := ((-98244083363 : Rat) / 1099511627776)
def q11EdgeS003G004082P06AtanUp : Rat := ((-49122041681 : Rat) / 549755813888)
def q11EdgeS003G004082P06AtanIndex : Nat := 1
theorem q11EdgeS003G004082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082P06AtanArgument = q11EdgeS003G004082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082P06AtanArgument = N3.frac (581603304884025121147) (91391615725000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt5 : (0 : Int) * 91391615725000000000 ≤ (581603304884025121147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581603304884025121147 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082P06AtanMagnitude = N3.frac (581603304884025121147) (91391615725000000000) := rfl
  have hInt8 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (581603304884025121147 : Int) * 91391615725000000000 = (581603304884025121147 : Int) * 91391615725000000000 := rfl
  have hBridge11 : q11EdgeS003G004082P06AtanArgument = q11EdgeS003G004082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082P06AtanMagnitude = q11EdgeS003G004082P06AtanReduced := by
  have hBridge1 : q11EdgeS003G004082P06AtanMagnitude = N3.frac (581603304884025121147) (91391615725000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt5 : (1 : Int) * 91391615725000000000 < (581603304884025121147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490211689159025121146 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (91391615725000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (581603304884025121147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (581603304884025121147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 91391615725000000000 * (581603304884025121147 : Int) = (91391615725000000000 : Int) * 1 * (581603304884025121147 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082P06AtanMagnitude) = N3.frac (91391615725000000000) (581603304884025121147) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082P06AtanReduced = N3.frac (91391615725000000000) (581603304884025121147) := rfl
  have hInt14 : (581603304884025121147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (581603304884025121147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (91391615725000000000 : Int) * 581603304884025121147 = (91391615725000000000 : Int) * 581603304884025121147 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082P06AtanMagnitude) = q11EdgeS003G004082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082P06AtanIndex_exact : atIdx q11EdgeS003G004082P06AtanReduced = q11EdgeS003G004082P06AtanIndex := by
  have hBridge1 : q11EdgeS003G004082P06AtanReduced = N3.frac (91391615725000000000) (581603304884025121147) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (581603304884025121147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581603304884025121146 rfl
  have hInt12 : (1 : Int) * 581603304884025121147 ≤ (91391615725000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 149529620915974878853 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G004082P06AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (581603304884025121147 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 581603304884025121146 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (91391615725000000000 : Int) * 8 < (3 : Int) * 581603304884025121147 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1013676988852075363440 rfl
  have hBridge25 : q11EdgeS003G004082P06AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G004082P06AtanIndex]
theorem q11EdgeS003G004082P06AtanRatio_exact : (q11EdgeS003G004082P06AtanReduced - (q11EdgeS003G004082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082P06AtanReduced * ((q11EdgeS003G004082P06AtanIndex : Rat) / 4)) = q11EdgeS003G004082P06AtanRatio := by
  have hBridge1 : q11EdgeS003G004082P06AtanReduced = N3.frac (91391615725000000000) (581603304884025121147) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G004082P06AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G004082P06AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G004082P06AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (581603304884025121147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2326413219536100484588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((91391615725000000000 : Int) * 4 - (1 : Int) * 581603304884025121147) * (2326413219536100484588 : Int) = (-216036841984025121147 : Int) * 581603304884025121147 * 4 := rfl
  have hBridge16 : (q11EdgeS003G004082P06AtanReduced - ((q11EdgeS003G004082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (-216036841984025121147) (2326413219536100484588) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (581603304884025121147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (581603304884025121147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91391615725000000000 : Int) * (1 : Int) * (581603304884025121147 : Int) = (22847903931250000000 : Int) * 581603304884025121147 * 4 := rfl
  have hBridge22 : (q11EdgeS003G004082P06AtanReduced * ((q11EdgeS003G004082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (22847903931250000000) (581603304884025121147) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (581603304884025121147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (581603304884025121147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 581603304884025121147 + (22847903931250000000 : Int) * 1) * (581603304884025121147 : Int) = (604451208815275121147 : Int) * 1 * 581603304884025121147 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082P06AtanReduced * ((q11EdgeS003G004082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (604451208815275121147) (581603304884025121147) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2326413219536100484588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (581603304884025121147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2417804835261100484588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (604451208815275121147 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-216036841984025121147 : Int) * 581603304884025121147 * (2417804835261100484588 : Int) = (-216036841984025121147 : Int) * 2326413219536100484588 * (604451208815275121147 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082P06AtanReduced - ((q11EdgeS003G004082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P06AtanReduced * ((q11EdgeS003G004082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-216036841984025121147) (2417804835261100484588) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082P06AtanRatio = N3.frac (-216036841984025121147) (2417804835261100484588) := rfl
  have hInt35 : (2417804835261100484588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2417804835261100484588 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-216036841984025121147 : Int) * 2417804835261100484588 = (-216036841984025121147 : Int) * 2417804835261100484588 := rfl
  have hBridge38 : ((q11EdgeS003G004082P06AtanReduced - ((q11EdgeS003G004082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P06AtanReduced * ((q11EdgeS003G004082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082P06AtanDown_exact : rdn q11EdgeS003G004082P06AtanRatio = q11EdgeS003G004082P06AtanDown := by
  have hBridge1 : q11EdgeS003G004082P06AtanRatio = N3.frac (-216036841984025121147) (2417804835261100484588) := rfl
  have hInt2 : 0 < (2417804835261100484588 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-98244083363 : Int) * 2417804835261100484588 ≤ (-216036841984025121147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1414079538169598530372 rfl
  have hInt4 : (-216036841984025121147 : Int) * 1099511627776 < ((-98244083363 : Int)+1) * 2417804835261100484588 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003725297091501954215 rfl
  have hBridge5 : (rdn q11EdgeS003G004082P06AtanRatio) = N3.frac (-98244083363) 1099511627776 := root129_rdn_cert (-98244083363 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98244083363 : Int) * 1099511627776 = (-98244083363 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082P06AtanRatio) = q11EdgeS003G004082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082P06AtanUp_exact : rup q11EdgeS003G004082P06AtanRatio = q11EdgeS003G004082P06AtanUp := by
  have hBridge1 : q11EdgeS003G004082P06AtanRatio = N3.frac (-216036841984025121147) (2417804835261100484588) := rfl
  have hInt2 : 0 < (2417804835261100484588 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-98244083362 : Int)-1) * 2417804835261100484588 < (-216036841984025121147 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1414079538169598530371 rfl
  have hInt4 : (-216036841984025121147 : Int) * 1099511627776 ≤ (-98244083362 : Int) * 2417804835261100484588 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1003725297091501954216 rfl
  have hBridge5 : (rup q11EdgeS003G004082P06AtanRatio) = N3.frac (-98244083362) 1099511627776 := root129_rup_cert (-98244083362 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P06AtanUp = N3.frac (-49122041681) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-98244083362 : Int) * 549755813888 = (-49122041681 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082P06AtanRatio) = q11EdgeS003G004082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082P06AtanH0 : Rat := ((8923797382789753593332165914172464973290647793546003227922852992877952760699309439438800872407513930207155399170483855371213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G004082P06AtanH1 : Rat := ((2455313978391144355173699054781690981332112514595673983828257919289569937254831616412869517785888283 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G004082P06AtanH2 : Rat := ((1217485489900965101574527289973633456698909037829063079580477202047538910013 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G004082P06AtanH3 : Rat := ((143796061935316993854327938545827634307511113248879 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G004082P06AtanH4 : Rat := ((13211316916518396081260015 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G004082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P06AtanP1 : Rat := ((9651899915836093389769 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G004082P06AtanP2 : Rat := ((93159171985316786660985998095685416953873361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G004082P06AtanP3 : Rat := ((899163004244439242314520662490618623935497251031088435712839043609 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G004082P06AtanP4 : Rat := ((8678631324989832006291797326334259146612615778157728270835397990035151627080740825436321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G004082P06AtanP5 : Rat := ((83765280955241843200458254600841222081092620587774871433729143578918621643357413278517688872407515723342399849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G004082P06AtanP6 : Rat := ((808494108201885462889767166593566476196388565167000793380830338500452204726941948274736621603637853052448563771540625923393803744881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G004082P06AtanH6_exact : hsum (-q11EdgeS003G004082P06AtanDown ^ 2) 6 0 = q11EdgeS003G004082P06AtanH6 := by
  have hBridge1 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98244083363 : Int) * (-98244083363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9651899915836093389769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06AtanDown ^ 2) = (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) := pow_two q11EdgeS003G004082P06AtanDown
  have hBridge8 : (q11EdgeS003G004082P06AtanDown ^ 2) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P06AtanDown ^ 2)) = N3.frac (-9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082P06AtanH5_exact : hsum (-q11EdgeS003G004082P06AtanDown ^ 2) 5 1 = q11EdgeS003G004082P06AtanH5 := by
  have hBridge1 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98244083363 : Int) * (-98244083363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9651899915836093389769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06AtanDown ^ 2) = (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) := pow_two q11EdgeS003G004082P06AtanDown
  have hBridge8 : (q11EdgeS003G004082P06AtanDown ^ 2) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P06AtanDown ^ 2)) = N3.frac (-9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-9651899915836093389769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH6)) = q11EdgeS003G004082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P06AtanDown ^ 2) 5 0 q11EdgeS003G004082P06AtanH6 q11EdgeS003G004082P06AtanH5 q11EdgeS003G004082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_915f50dea9973220 : q11EdgeS003G004082P06AtanH4 = N3.frac (13211316916518396081260015) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P06AtanH4_exact : hsum (-q11EdgeS003G004082P06AtanDown ^ 2) 4 2 = q11EdgeS003G004082P06AtanH4 := by
  have hBridge1 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98244083363 : Int) * (-98244083363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9651899915836093389769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06AtanDown ^ 2) = (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) := pow_two q11EdgeS003G004082P06AtanDown
  have hBridge8 : (q11EdgeS003G004082P06AtanDown ^ 2) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P06AtanDown ^ 2)) = N3.frac (-9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P06AtanH4 = N3.frac (13211316916518396081260015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_915f50dea9973220
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-9651899915836093389769 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-9651899915836093389769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH5) = N3.frac (-9651899915836093389769) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-9651899915836093389769 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13211316916518396081260015 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH5)) = N3.frac (13211316916518396081260015) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13211316916518396081260015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13211316916518396081260015 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH5)) = q11EdgeS003G004082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P06AtanDown ^ 2) 4 1 q11EdgeS003G004082P06AtanH5 q11EdgeS003G004082P06AtanH4 q11EdgeS003G004082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b9bf7d4f8de83921 : q11EdgeS003G004082P06AtanH3 = N3.frac (143796061935316993854327938545827634307511113248879) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P06AtanH3_exact : hsum (-q11EdgeS003G004082P06AtanDown ^ 2) 3 3 = q11EdgeS003G004082P06AtanH3 := by
  have hBridge1 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98244083363 : Int) * (-98244083363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9651899915836093389769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06AtanDown ^ 2) = (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) := pow_two q11EdgeS003G004082P06AtanDown
  have hBridge8 : (q11EdgeS003G004082P06AtanDown ^ 2) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P06AtanDown ^ 2)) = N3.frac (-9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P06AtanH3 = N3.frac (143796061935316993854327938545827634307511113248879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9bf7d4f8de83921
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P06AtanH4 = N3.frac (13211316916518396081260015) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_915f50dea9973220
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-9651899915836093389769 : Int) * (13211316916518396081260015 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-127514308634627863976694270440626376918029786535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH4) = N3.frac (-127514308634627863976694270440626376918029786535) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-127514308634627863976694270440626376918029786535 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143796061935316993854327938545827634307511113248879 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH4)) = N3.frac (143796061935316993854327938545827634307511113248879) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143796061935316993854327938545827634307511113248879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143796061935316993854327938545827634307511113248879 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH4)) = q11EdgeS003G004082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P06AtanDown ^ 2) 3 2 q11EdgeS003G004082P06AtanH4 q11EdgeS003G004082P06AtanH3 q11EdgeS003G004082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e78b5a2790f8b5ee : q11EdgeS003G004082P06AtanH2 = N3.frac (1217485489900965101574527289973633456698909037829063079580477202047538910013) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P06AtanH2_exact : hsum (-q11EdgeS003G004082P06AtanDown ^ 2) 2 4 = q11EdgeS003G004082P06AtanH2 := by
  have hBridge1 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98244083363 : Int) * (-98244083363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9651899915836093389769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06AtanDown ^ 2) = (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) := pow_two q11EdgeS003G004082P06AtanDown
  have hBridge8 : (q11EdgeS003G004082P06AtanDown ^ 2) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P06AtanDown ^ 2)) = N3.frac (-9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P06AtanH2 = N3.frac (1217485489900965101574527289973633456698909037829063079580477202047538910013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e78b5a2790f8b5ee
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P06AtanH3 = N3.frac (143796061935316993854327938545827634307511113248879) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b9bf7d4f8de83921
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-9651899915836093389769 : Int) * (143796061935316993854327938545827634307511113248879 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1387905198091047765339575608241814953907460541148171679559179089649318951 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH3) = N3.frac (-1387905198091047765339575608241814953907460541148171679559179089649318951) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1387905198091047765339575608241814953907460541148171679559179089649318951 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1217485489900965101574527289973633456698909037829063079580477202047538910013 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH3)) = N3.frac (1217485489900965101574527289973633456698909037829063079580477202047538910013) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1217485489900965101574527289973633456698909037829063079580477202047538910013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1217485489900965101574527289973633456698909037829063079580477202047538910013 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH3)) = q11EdgeS003G004082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P06AtanDown ^ 2) 2 3 q11EdgeS003G004082P06AtanH3 q11EdgeS003G004082P06AtanH2 q11EdgeS003G004082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_73aa0a09ddafbd58 : q11EdgeS003G004082P06AtanH1 = N3.frac (2455313978391144355173699054781690981332112514595673983828257919289569937254831616412869517785888283) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P06AtanH1_exact : hsum (-q11EdgeS003G004082P06AtanDown ^ 2) 1 5 = q11EdgeS003G004082P06AtanH1 := by
  have hBridge1 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98244083363 : Int) * (-98244083363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9651899915836093389769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06AtanDown ^ 2) = (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) := pow_two q11EdgeS003G004082P06AtanDown
  have hBridge8 : (q11EdgeS003G004082P06AtanDown ^ 2) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P06AtanDown ^ 2)) = N3.frac (-9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P06AtanH1 = N3.frac (2455313978391144355173699054781690981332112514595673983828257919289569937254831616412869517785888283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73aa0a09ddafbd58
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P06AtanH2 = N3.frac (1217485489900965101574527289973633456698909037829063079580477202047538910013) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e78b5a2790f8b5ee
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9651899915836093389769 : Int) * (1217485489900965101574527289973633456698909037829063079580477202047538910013 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-11751048097506789992551015844141711034011208726259965460575137745093846021808218863651692625856997 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH2) = N3.frac (-11751048097506789992551015844141711034011208726259965460575137745093846021808218863651692625856997) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-11751048097506789992551015844141711034011208726259965460575137745093846021808218863651692625856997 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2455313978391144355173699054781690981332112514595673983828257919289569937254831616412869517785888283 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH2)) = N3.frac (2455313978391144355173699054781690981332112514595673983828257919289569937254831616412869517785888283) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2455313978391144355173699054781690981332112514595673983828257919289569937254831616412869517785888283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2455313978391144355173699054781690981332112514595673983828257919289569937254831616412869517785888283 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH2)) = q11EdgeS003G004082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P06AtanDown ^ 2) 1 4 q11EdgeS003G004082P06AtanH2 q11EdgeS003G004082P06AtanH1 q11EdgeS003G004082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6cc90da019d623ca : q11EdgeS003G004082P06AtanH0 = N3.frac (8923797382789753593332165914172464973290647793546003227922852992877952760699309439438800872407513930207155399170483855371213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P06AtanH0_exact : hsum (-q11EdgeS003G004082P06AtanDown ^ 2) 0 6 = q11EdgeS003G004082P06AtanH0 := by
  have hBridge1 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-98244083363 : Int) * (-98244083363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9651899915836093389769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P06AtanDown ^ 2) = (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) := pow_two q11EdgeS003G004082P06AtanDown
  have hBridge8 : (q11EdgeS003G004082P06AtanDown ^ 2) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P06AtanDown ^ 2)) = N3.frac (-9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P06AtanH0 = N3.frac (8923797382789753593332165914172464973290647793546003227922852992877952760699309439438800872407513930207155399170483855371213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6cc90da019d623ca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P06AtanH1 = N3.frac (2455313978391144355173699054781690981332112514595673983828257919289569937254831616412869517785888283) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_73aa0a09ddafbd58
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-9651899915836093389769 : Int) * (2455313978391144355173699054781690981332112514595673983828257919289569937254831616412869517785888283 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-23698444781384669825594016817971171261782778607256244035381677535391249589045299952920276708163655718249091715086209176627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH1) = N3.frac (-23698444781384669825594016817971171261782778607256244035381677535391249589045299952920276708163655718249091715086209176627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-23698444781384669825594016817971171261782778607256244035381677535391249589045299952920276708163655718249091715086209176627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8923797382789753593332165914172464973290647793546003227922852992877952760699309439438800872407513930207155399170483855371213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH1)) = N3.frac (8923797382789753593332165914172464973290647793546003227922852992877952760699309439438800872407513930207155399170483855371213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8923797382789753593332165914172464973290647793546003227922852992877952760699309439438800872407513930207155399170483855371213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8923797382789753593332165914172464973290647793546003227922852992877952760699309439438800872407513930207155399170483855371213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P06AtanDown ^ 2)) * q11EdgeS003G004082P06AtanH1)) = q11EdgeS003G004082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P06AtanDown ^ 2) 0 5 q11EdgeS003G004082P06AtanH1 q11EdgeS003G004082P06AtanH0 q11EdgeS003G004082P06AtanH1_exact hBridge33
theorem q11EdgeS003G004082P06AtanP0_exact : (q11EdgeS003G004082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P06AtanP0 := by
  have hBridge1 : q11EdgeS003G004082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3c8131c02fc7e628 : q11EdgeS003G004082P06AtanP1 = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P06AtanP1_exact : (q11EdgeS003G004082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P06AtanP1 := by
  have hBridge1 : q11EdgeS003G004082P06AtanP1 = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c8131c02fc7e628
  have hBridge2 : q11EdgeS003G004082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98244083363 : Int) * (-98244083363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9651899915836093389769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P06AtanDown ^ 2) = (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) := pow_two q11EdgeS003G004082P06AtanDown
  have hBridge10 : (q11EdgeS003G004082P06AtanDown ^ 2) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (9651899915836093389769 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9651899915836093389769 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P06AtanP0 * (q11EdgeS003G004082P06AtanDown ^ 2)) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9651899915836093389769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (9651899915836093389769 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P06AtanP0 * (q11EdgeS003G004082P06AtanDown ^ 2)) = q11EdgeS003G004082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P06AtanDown ^ 2) 0 q11EdgeS003G004082P06AtanP0 q11EdgeS003G004082P06AtanP1 q11EdgeS003G004082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_716101fc8c5417b7 : q11EdgeS003G004082P06AtanP2 = N3.frac (93159171985316786660985998095685416953873361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P06AtanP2_exact : (q11EdgeS003G004082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P06AtanP2 := by
  have hBridge1 : q11EdgeS003G004082P06AtanP2 = N3.frac (93159171985316786660985998095685416953873361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_716101fc8c5417b7
  have hBridge2 : q11EdgeS003G004082P06AtanP1 = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c8131c02fc7e628
  have hBridge3 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98244083363 : Int) * (-98244083363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9651899915836093389769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P06AtanDown ^ 2) = (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) := pow_two q11EdgeS003G004082P06AtanDown
  have hBridge10 : (q11EdgeS003G004082P06AtanDown ^ 2) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9651899915836093389769 : Int) * (9651899915836093389769 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (93159171985316786660985998095685416953873361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P06AtanP1 * (q11EdgeS003G004082P06AtanDown ^ 2)) = N3.frac (93159171985316786660985998095685416953873361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (93159171985316786660985998095685416953873361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (93159171985316786660985998095685416953873361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P06AtanP1 * (q11EdgeS003G004082P06AtanDown ^ 2)) = q11EdgeS003G004082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P06AtanDown ^ 2) 1 q11EdgeS003G004082P06AtanP1 q11EdgeS003G004082P06AtanP2 q11EdgeS003G004082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_ba264fdbbbf5632d : q11EdgeS003G004082P06AtanP3 = N3.frac (899163004244439242314520662490618623935497251031088435712839043609) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P06AtanP3_exact : (q11EdgeS003G004082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P06AtanP3 := by
  have hBridge1 : q11EdgeS003G004082P06AtanP3 = N3.frac (899163004244439242314520662490618623935497251031088435712839043609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba264fdbbbf5632d
  have hBridge2 : q11EdgeS003G004082P06AtanP2 = N3.frac (93159171985316786660985998095685416953873361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_716101fc8c5417b7
  have hBridge3 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98244083363 : Int) * (-98244083363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9651899915836093389769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P06AtanDown ^ 2) = (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) := pow_two q11EdgeS003G004082P06AtanDown
  have hBridge10 : (q11EdgeS003G004082P06AtanDown ^ 2) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (93159171985316786660985998095685416953873361 : Int) * (9651899915836093389769 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (899163004244439242314520662490618623935497251031088435712839043609 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P06AtanP2 * (q11EdgeS003G004082P06AtanDown ^ 2)) = N3.frac (899163004244439242314520662490618623935497251031088435712839043609) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (899163004244439242314520662490618623935497251031088435712839043609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (899163004244439242314520662490618623935497251031088435712839043609 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P06AtanP2 * (q11EdgeS003G004082P06AtanDown ^ 2)) = q11EdgeS003G004082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P06AtanDown ^ 2) 2 q11EdgeS003G004082P06AtanP2 q11EdgeS003G004082P06AtanP3 q11EdgeS003G004082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c1e08557a7346e65 : q11EdgeS003G004082P06AtanP4 = N3.frac (8678631324989832006291797326334259146612615778157728270835397990035151627080740825436321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P06AtanP4_exact : (q11EdgeS003G004082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P06AtanP4 := by
  have hBridge1 : q11EdgeS003G004082P06AtanP4 = N3.frac (8678631324989832006291797326334259146612615778157728270835397990035151627080740825436321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1e08557a7346e65
  have hBridge2 : q11EdgeS003G004082P06AtanP3 = N3.frac (899163004244439242314520662490618623935497251031088435712839043609) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_ba264fdbbbf5632d
  have hBridge3 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98244083363 : Int) * (-98244083363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9651899915836093389769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P06AtanDown ^ 2) = (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) := pow_two q11EdgeS003G004082P06AtanDown
  have hBridge10 : (q11EdgeS003G004082P06AtanDown ^ 2) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (899163004244439242314520662490618623935497251031088435712839043609 : Int) * (9651899915836093389769 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (8678631324989832006291797326334259146612615778157728270835397990035151627080740825436321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P06AtanP3 * (q11EdgeS003G004082P06AtanDown ^ 2)) = N3.frac (8678631324989832006291797326334259146612615778157728270835397990035151627080740825436321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8678631324989832006291797326334259146612615778157728270835397990035151627080740825436321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (8678631324989832006291797326334259146612615778157728270835397990035151627080740825436321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P06AtanP3 * (q11EdgeS003G004082P06AtanDown ^ 2)) = q11EdgeS003G004082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P06AtanDown ^ 2) 3 q11EdgeS003G004082P06AtanP3 q11EdgeS003G004082P06AtanP4 q11EdgeS003G004082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_469c71f940c29e59 : q11EdgeS003G004082P06AtanP5 = N3.frac (83765280955241843200458254600841222081092620587774871433729143578918621643357413278517688872407515723342399849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P06AtanP5_exact : (q11EdgeS003G004082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P06AtanP5 := by
  have hBridge1 : q11EdgeS003G004082P06AtanP5 = N3.frac (83765280955241843200458254600841222081092620587774871433729143578918621643357413278517688872407515723342399849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_469c71f940c29e59
  have hBridge2 : q11EdgeS003G004082P06AtanP4 = N3.frac (8678631324989832006291797326334259146612615778157728270835397990035151627080740825436321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1e08557a7346e65
  have hBridge3 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98244083363 : Int) * (-98244083363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9651899915836093389769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P06AtanDown ^ 2) = (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) := pow_two q11EdgeS003G004082P06AtanDown
  have hBridge10 : (q11EdgeS003G004082P06AtanDown ^ 2) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8678631324989832006291797326334259146612615778157728270835397990035151627080740825436321 : Int) * (9651899915836093389769 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (83765280955241843200458254600841222081092620587774871433729143578918621643357413278517688872407515723342399849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P06AtanP4 * (q11EdgeS003G004082P06AtanDown ^ 2)) = N3.frac (83765280955241843200458254600841222081092620587774871433729143578918621643357413278517688872407515723342399849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83765280955241843200458254600841222081092620587774871433729143578918621643357413278517688872407515723342399849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (83765280955241843200458254600841222081092620587774871433729143578918621643357413278517688872407515723342399849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P06AtanP4 * (q11EdgeS003G004082P06AtanDown ^ 2)) = q11EdgeS003G004082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P06AtanDown ^ 2) 4 q11EdgeS003G004082P06AtanP4 q11EdgeS003G004082P06AtanP5 q11EdgeS003G004082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_4184f1788e3cf7a9 : q11EdgeS003G004082P06AtanP6 = N3.frac (808494108201885462889767166593566476196388565167000793380830338500452204726941948274736621603637853052448563771540625923393803744881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P06AtanP6_exact : (q11EdgeS003G004082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P06AtanP6 := by
  have hBridge1 : q11EdgeS003G004082P06AtanP6 = N3.frac (808494108201885462889767166593566476196388565167000793380830338500452204726941948274736621603637853052448563771540625923393803744881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4184f1788e3cf7a9
  have hBridge2 : q11EdgeS003G004082P06AtanP5 = N3.frac (83765280955241843200458254600841222081092620587774871433729143578918621643357413278517688872407515723342399849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_469c71f940c29e59
  have hBridge3 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-98244083363 : Int) * (-98244083363 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (9651899915836093389769 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P06AtanDown ^ 2) = (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanDown) := pow_two q11EdgeS003G004082P06AtanDown
  have hBridge10 : (q11EdgeS003G004082P06AtanDown ^ 2) = N3.frac (9651899915836093389769) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83765280955241843200458254600841222081092620587774871433729143578918621643357413278517688872407515723342399849 : Int) * (9651899915836093389769 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (808494108201885462889767166593566476196388565167000793380830338500452204726941948274736621603637853052448563771540625923393803744881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P06AtanP5 * (q11EdgeS003G004082P06AtanDown ^ 2)) = N3.frac (808494108201885462889767166593566476196388565167000793380830338500452204726941948274736621603637853052448563771540625923393803744881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (808494108201885462889767166593566476196388565167000793380830338500452204726941948274736621603637853052448563771540625923393803744881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (808494108201885462889767166593566476196388565167000793380830338500452204726941948274736621603637853052448563771540625923393803744881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P06AtanP5 * (q11EdgeS003G004082P06AtanDown ^ 2)) = q11EdgeS003G004082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P06AtanDown ^ 2) 5 q11EdgeS003G004082P06AtanP5 q11EdgeS003G004082P06AtanP6 q11EdgeS003G004082P06AtanP5_exact hBridge19
def q11EdgeS003G004082P06AtanSeries : QI := ⟨((-13778410239433315607929390975252546323566966603041581137682119732915166828381142777473589072174466940177746418587449291816932763097371638730804959937495669856267 : Rat) / (45045 * 2 ^ 520)), ((-13778410239292145996225833870174234329861159689729500977683020366411862260634552047810189001382138483294601124033578012296645646616590882105361980154572621293557 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G004082P06AtanShifted : QI := ⟨((2298195849786855710200328291477486093894111380501166145063512385343877765587872365097489596090835338354108977354128792297585550955311042176182397189903480301228784723676722149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2298195849800318693523690824634729375098064802552281325791566534933250377579064642641741311129943221211527609247998812205464372216469986485009333886182079542795194512225504283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G004082P06AtanPositive : QI := ⟨((20863177128660178236449277803230669081831368011379645232096215791739366776605637009966864636569944130275149216749854282204764843243262108922094438092432864600689725219920507877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20863177128673641219846365276354253218302693498377560014730069261810744315317966717349061525038576295794926299298134478492074509847684024930226470449266167607299726771101010971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G004082P06AtanValue : QI := ⟨((777867905209 : Rat) / 549755813888), ((388933952605 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_c697518a11e54821 : q11EdgeS003G004082P06AtanSeries.lo = N3.frac (-13778410239433315607929390975252546323566966603041581137682119732915166828381142777473589072174466940177746418587449291816932763097371638730804959937495669856267) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_605e03698cb84ec6 : q11EdgeS003G004082P06AtanSeries.hi = N3.frac (-13778410239292145996225833870174234329861159689729500977683020366411862260634552047810189001382138483294601124033578012296645646616590882105361980154572621293557) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P06AtanSeries_exact : atser q11EdgeS003G004082P06AtanRatio = q11EdgeS003G004082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082P06AtanRatio q11EdgeS003G004082P06AtanDown q11EdgeS003G004082P06AtanUp q11EdgeS003G004082P06AtanH0 q11EdgeS003G004082P06AtanP6 q11EdgeS003G004082P06AtanSeries
    q11EdgeS003G004082P06AtanDown_exact q11EdgeS003G004082P06AtanUp_exact q11EdgeS003G004082P06AtanH0_exact q11EdgeS003G004082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P06AtanDown = N3.frac (-98244083363) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082P06AtanUp = N3.frac (-49122041681) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G004082P06AtanH0 = N3.frac (8923797382789753593332165914172464973290647793546003227922852992877952760699309439438800872407513930207155399170483855371213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6cc90da019d623ca
  have hBridge7 : q11EdgeS003G004082P06AtanP6 = N3.frac (808494108201885462889767166593566476196388565167000793380830338500452204726941948274736621603637853052448563771540625923393803744881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_4184f1788e3cf7a9
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-98244083363 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98244083362 rfl
  have hBridge11 : q11EdgeS003G004082P06AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-98244083363 : Int) * (8923797382789753593332165914172464973290647793546003227922852992877952760699309439438800872407513930207155399170483855371213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-876710293989317773525554109021306751995163970257405554499519858765095636306918946744758352845560925066855538895200556936135085282429319 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanH0) = N3.frac (-876710293989317773525554109021306751995163970257405554499519858765095636306918946744758352845560925066855538895200556936135085282429319) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G004082P06AtanDown) = N3.frac (98244083363) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-98244083363) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (98244083363 : Int) * (808494108201885462889767166593566476196388565167000793380830338500452204726941948274736621603637853052448563771540625923393803744881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (79429762564680377449920128394478653626920153355806783961593434381797934814390827418364858679696783979347100710440858940159099706989750548514803 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G004082P06AtanDown) * q11EdgeS003G004082P06AtanP6) = N3.frac (79429762564680377449920128394478653626920153355806783961593434381797934814390827418364858679696783979347100710440858940159099706989750548514803) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (79429762564680377449920128394478653626920153355806783961593434381797934814390827418364858679696783979347100710440858940159099706989750548514803 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (79429762564680377449920128394478653626920153355806783961593434381797934814390827418364858679696783979347100710440858940159099706989750548514803 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G004082P06AtanDown) * q11EdgeS003G004082P06AtanP6) / (13 : Rat)) = N3.frac (79429762564680377449920128394478653626920153355806783961593434381797934814390827418364858679696783979347100710440858940159099706989750548514803) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-876710293989317773525554109021306751995163970257405554499519858765095636306918946744758352845560925066855538895200556936135085282429319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (79429762564680377449920128394478653626920153355806783961593434381797934814390827418364858679696783979347100710440858940159099706989750548514803 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13778410239433315607929390975252546323566966603041581137682119732915166828381142777473589072174466940177746418587449291816932763097371638730804959937495669856267 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanH0) - (((-q11EdgeS003G004082P06AtanDown) * q11EdgeS003G004082P06AtanP6) / (13 : Rat))) = N3.frac (-13778410239433315607929390975252546323566966603041581137682119732915166828381142777473589072174466940177746418587449291816932763097371638730804959937495669856267) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-876710293989317773525554109021306751995163970257405554499519858765095636306918946744758352845560925066855538895200556936135085282429319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (79429762564680377449920128394478653626920153355806783961593434381797934814390827418364858679696783979347100710440858940159099706989750548514803 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13778410239432765159674817740236818377077192865971946581019363991902312985880876917785325343740457671707096119874472416409009407944916336169835520966194462271477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanH0) + (((-q11EdgeS003G004082P06AtanDown) * q11EdgeS003G004082P06AtanP6) / (13 : Rat))) = N3.frac (-13778410239432765159674817740236818377077192865971946581019363991902312985880876917785325343740457671707096119874472416409009407944916336169835520966194462271477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-49122041681 : Int) * 1099511627776 - (-98244083363 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G004082P06AtanUp - q11EdgeS003G004082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-13778410239432765159674817740236818377077192865971946581019363991902312985880876917785325343740457671707096119874472416409009407944916336169835520966194462271477 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-13778410239292145996225833870174234329861159689729500977683020366411862260634552047810189001382138483294601124033578012296645646616590882105361980154572621293557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanH0) + (((-q11EdgeS003G004082P06AtanDown) * q11EdgeS003G004082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P06AtanUp - q11EdgeS003G004082P06AtanDown)) = N3.frac (-13778410239292145996225833870174234329861159689729500977683020366411862260634552047810189001382138483294601124033578012296645646616590882105361980154572621293557) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G004082P06AtanSeries.lo = N3.frac (-13778410239433315607929390975252546323566966603041581137682119732915166828381142777473589072174466940177746418587449291816932763097371638730804959937495669856267) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c697518a11e54821
  have hBridge53 : q11EdgeS003G004082P06AtanSeries.hi = N3.frac (-13778410239292145996225833870174234329861159689729500977683020366411862260634552047810189001382138483294601124033578012296645646616590882105361980154572621293557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_605e03698cb84ec6
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-13778410239433315607929390975252546323566966603041581137682119732915166828381142777473589072174466940177746418587449291816932763097371638730804959937495669856267 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13778410239433315607929390975252546323566966603041581137682119732915166828381142777473589072174466940177746418587449291816932763097371638730804959937495669856267 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanH0) - (((-q11EdgeS003G004082P06AtanDown) * q11EdgeS003G004082P06AtanP6) / (13 : Rat))) = q11EdgeS003G004082P06AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-13778410239292145996225833870174234329861159689729500977683020366411862260634552047810189001382138483294601124033578012296645646616590882105361980154572621293557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-13778410239292145996225833870174234329861159689729500977683020366411862260634552047810189001382138483294601124033578012296645646616590882105361980154572621293557 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G004082P06AtanDown * q11EdgeS003G004082P06AtanH0) + (((-q11EdgeS003G004082P06AtanDown) * q11EdgeS003G004082P06AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P06AtanUp - q11EdgeS003G004082P06AtanDown)) = q11EdgeS003G004082P06AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_47b1145033e9429a : q11EdgeS003G004082P06AtanShifted.lo = N3.frac (2298195849786855710200328291477486093894111380501166145063512385343877765587872365097489596090835338354108977354128792297585550955311042176182397189903480301228784723676722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_27f49d4d244b10e2 : q11EdgeS003G004082P06AtanShifted.hi = N3.frac (2298195849800318693523690824634729375098064802552281325791566534933250377579064642641741311129943221211527609247998812205464372216469986485009333886182079542795194512225504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P06AtanShifted_exact : atanS q11EdgeS003G004082P06AtanReduced = q11EdgeS003G004082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082P06AtanReduced q11EdgeS003G004082P06AtanRatio q11EdgeS003G004082P06AtanIndex q11EdgeS003G004082P06AtanSeries q11EdgeS003G004082P06AtanShifted
    q11EdgeS003G004082P06AtanIndex_exact q11EdgeS003G004082P06AtanRatio_exact q11EdgeS003G004082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G004082P06AtanSeries.lo = N3.frac (-13778410239433315607929390975252546323566966603041581137682119732915166828381142777473589072174466940177746418587449291816932763097371638730804959937495669856267) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c697518a11e54821
  have hBridge9 : q11EdgeS003G004082P06AtanSeries.hi = N3.frac (-13778410239292145996225833870174234329861159689729500977683020366411862260634552047810189001382138483294601124033578012296645646616590882105361980154572621293557) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_605e03698cb84ec6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13778410239433315607929390975252546323566966603041581137682119732915166828381142777473589072174466940177746418587449291816932763097371638730804959937495669856267 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2298195849786855710200328291477486093894111380501166145063512385343877765587872365097489596090835338354108977354128792297585550955311042176182397189903480301228784723676722149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G004082P06AtanSeries.lo) = N3.frac (2298195849786855710200328291477486093894111380501166145063512385343877765587872365097489596090835338354108977354128792297585550955311042176182397189903480301228784723676722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-13778410239292145996225833870174234329861159689729500977683020366411862260634552047810189001382138483294601124033578012296645646616590882105361980154572621293557 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2298195849800318693523690824634729375098064802552281325791566534933250377579064642641741311129943221211527609247998812205464372216469986485009333886182079542795194512225504283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G004082P06AtanSeries.hi) = N3.frac (2298195849800318693523690824634729375098064802552281325791566534933250377579064642641741311129943221211527609247998812205464372216469986485009333886182079542795194512225504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G004082P06AtanShifted.lo = N3.frac (2298195849786855710200328291477486093894111380501166145063512385343877765587872365097489596090835338354108977354128792297585550955311042176182397189903480301228784723676722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47b1145033e9429a
  have hBridge21 : q11EdgeS003G004082P06AtanShifted.hi = N3.frac (2298195849800318693523690824634729375098064802552281325791566534933250377579064642641741311129943221211527609247998812205464372216469986485009333886182079542795194512225504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27f49d4d244b10e2
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2298195849786855710200328291477486093894111380501166145063512385343877765587872365097489596090835338354108977354128792297585550955311042176182397189903480301228784723676722149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2298195849786855710200328291477486093894111380501166145063512385343877765587872365097489596090835338354108977354128792297585550955311042176182397189903480301228784723676722149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G004082P06AtanSeries.lo) = q11EdgeS003G004082P06AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2298195849800318693523690824634729375098064802552281325791566534933250377579064642641741311129943221211527609247998812205464372216469986485009333886182079542795194512225504283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2298195849800318693523690824634729375098064802552281325791566534933250377579064642641741311129943221211527609247998812205464372216469986485009333886182079542795194512225504283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G004082P06AtanSeries.hi) = q11EdgeS003G004082P06AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G004082P06AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f844f2c519319c39 : q11EdgeS003G004082P06AtanPositive.lo = N3.frac (20863177128660178236449277803230669081831368011379645232096215791739366776605637009966864636569944130275149216749854282204764843243262108922094438092432864600689725219920507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_17a52f5125c2e6c0 : q11EdgeS003G004082P06AtanPositive.hi = N3.frac (20863177128673641219846365276354253218302693498377560014730069261810744315317966717349061525038576295794926299298134478492074509847684024930226470449266167607299726771101010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P06AtanPositive_exact : atanP q11EdgeS003G004082P06AtanMagnitude = q11EdgeS003G004082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082P06AtanMagnitude q11EdgeS003G004082P06AtanReduced q11EdgeS003G004082P06AtanShifted q11EdgeS003G004082P06AtanPositive
    q11EdgeS003G004082P06AtanReduced_exact q11EdgeS003G004082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P06AtanMagnitude = N3.frac (581603304884025121147) (91391615725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt7 : (1 : Int) * 91391615725000000000 < (581603304884025121147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 490211689159025121146 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082P06AtanShifted.lo = N3.frac (2298195849786855710200328291477486093894111380501166145063512385343877765587872365097489596090835338354108977354128792297585550955311042176182397189903480301228784723676722149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47b1145033e9429a
  have hBridge24 : q11EdgeS003G004082P06AtanShifted.hi = N3.frac (2298195849800318693523690824634729375098064802552281325791566534933250377579064642641741311129943221211527609247998812205464372216469986485009333886182079542795194512225504283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_27f49d4d244b10e2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2298195849800318693523690824634729375098064802552281325791566534933250377579064642641741311129943221211527609247998812205464372216469986485009333886182079542795194512225504283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20863177128660178236449277803230669081831368011379645232096215791739366776605637009966864636569944130275149216749854282204764843243262108922094438092432864600689725219920507877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P06AtanShifted.hi) = N3.frac (20863177128660178236449277803230669081831368011379645232096215791739366776605637009966864636569944130275149216749854282204764843243262108922094438092432864600689725219920507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2298195849786855710200328291477486093894111380501166145063512385343877765587872365097489596090835338354108977354128792297585550955311042176182397189903480301228784723676722149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20863177128673641219846365276354253218302693498377560014730069261810744315317966717349061525038576295794926299298134478492074509847684024930226470449266167607299726771101010971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P06AtanShifted.lo) = N3.frac (20863177128673641219846365276354253218302693498377560014730069261810744315317966717349061525038576295794926299298134478492074509847684024930226470449266167607299726771101010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082P06AtanPositive.lo = N3.frac (20863177128660178236449277803230669081831368011379645232096215791739366776605637009966864636569944130275149216749854282204764843243262108922094438092432864600689725219920507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f844f2c519319c39
  have hBridge46 : q11EdgeS003G004082P06AtanPositive.hi = N3.frac (20863177128673641219846365276354253218302693498377560014730069261810744315317966717349061525038576295794926299298134478492074509847684024930226470449266167607299726771101010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17a52f5125c2e6c0
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20863177128660178236449277803230669081831368011379645232096215791739366776605637009966864636569944130275149216749854282204764843243262108922094438092432864600689725219920507877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20863177128660178236449277803230669081831368011379645232096215791739366776605637009966864636569944130275149216749854282204764843243262108922094438092432864600689725219920507877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P06AtanShifted.hi) = q11EdgeS003G004082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20863177128673641219846365276354253218302693498377560014730069261810744315317966717349061525038576295794926299298134478492074509847684024930226470449266167607299726771101010971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20863177128673641219846365276354253218302693498377560014730069261810744315317966717349061525038576295794926299298134478492074509847684024930226470449266167607299726771101010971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P06AtanShifted.lo) = q11EdgeS003G004082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082P06AtanValue_exact : atanI q11EdgeS003G004082P06AtanArgument = q11EdgeS003G004082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082P06AtanArgument q11EdgeS003G004082P06AtanMagnitude q11EdgeS003G004082P06AtanPositive q11EdgeS003G004082P06AtanValue
    q11EdgeS003G004082P06AtanMagnitude_exact q11EdgeS003G004082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P06AtanArgument = N3.frac (581603304884025121147) (91391615725000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (91391615725000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91391615724999999999 rfl
  have hInt7 : (0 : Int) * 91391615725000000000 ≤ (581603304884025121147 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 581603304884025121147 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P06AtanPositive.lo = N3.frac (20863177128660178236449277803230669081831368011379645232096215791739366776605637009966864636569944130275149216749854282204764843243262108922094438092432864600689725219920507877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f844f2c519319c39
  have hBridge10 : q11EdgeS003G004082P06AtanPositive.hi = N3.frac (20863177128673641219846365276354253218302693498377560014730069261810744315317966717349061525038576295794926299298134478492074509847684024930226470449266167607299726771101010971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_17a52f5125c2e6c0
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1555735810418 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20863177128660178236449277803230669081831368011379645232096215791739366776605637009966864636569944130275149216749854282204764843243262108922094438092432864600689725219920507877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1428732426969745261096648498306160499801609060018965887258020238654045659190693968134288868172468932315591415882741955679177058753050411125020069175575772872957197164899991552 rfl
  have hInt13 : (20863177128660178236449277803230669081831368011379645232096215791739366776605637009966864636569944130275149216749854282204764843243262108922094438092432864600689725219920507877 : Int) * 1099511627776 < ((1555735810418 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13316255566298425792377764491053759881358255036382019456969465728934989026714162564337401262709566343570577652769852384181842073357890341883698283350768419127042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G004082P06AtanPositive.lo) = N3.frac (1555735810418) 1099511627776 := root129_rdn_cert (1555735810418 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1555735810420 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20863177128673641219846365276354253218302693498377560014730069261810744315317966717349061525038576295794926299298134478492074509847684024930226470449266167607299726771101010971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1486451223354483959192880615824655076034951135099426024676950767303102538286902038730674964132394809749303076434790915825965476232112607905188382133629274013317128443444330495 rfl
  have hInt17 : (20863177128673641219846365276354253218302693498377560014730069261810744315317966717349061525038576295794926299298134478492074509847684024930226470449266167607299726771101010971 : Int) * 1099511627776 ≤ (1555735810420 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13258536769913687094281532373535265305124912961301559319550535200285932147617954493741015166749640466136865992217803424035053655878828145103529970392714917986682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G004082P06AtanPositive.hi) = N3.frac (1555735810420) 1099511627776 := root129_rup_cert (1555735810420 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082P06AtanValue.lo = N3.frac (777867905209) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G004082P06AtanValue.hi = N3.frac (388933952605) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1555735810418 : Int) * 549755813888 = (777867905209 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082P06AtanPositive.lo) = q11EdgeS003G004082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1555735810420 : Int) * 274877906944 = (388933952605 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082P06AtanPositive.hi) = q11EdgeS003G004082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082P06 : EV := ⟨⟨((-335408562095 : Rat) / 549755813888), ((-670817124187 : Rat) / 1099511627776)⟩, ⟨((92514528089 : Rat) / 274877906944), ((370058112357 : Rat) / 1099511627776)⟩, ⟨((777867905209 : Rat) / 549755813888), ((388933952605 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS003G004082P06AtU_exact : edge q11EdgeS003G004082P06U q11EdgeS003G004082Y = q11EdgeS003G004082P06 := by
  refine q11Edge082_exact q11EdgeS003G004082P06U q11EdgeS003G004082Y q11EdgeS003G004082P06LogArgument q11EdgeS003G004082P06AtanArgument q11EdgeS003G004082P06LogValue q11EdgeS003G004082P06AtanValue q11EdgeS003G004082P06
    q11EdgeS003G004082P06LogArgument_exact q11EdgeS003G004082P06AtanArgument_exact q11EdgeS003G004082P06LogValue_exact q11EdgeS003G004082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P06U = N3.frac (1744809914652075363441) (1261467645059924045000) := rfl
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
  have hInt18 : (0 : Int) * 1261467645059924045000 ≤ (1744809914652075363441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1744809914652075363441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082P06LogValue.lo = N3.frac (92514528089) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G004082P06LogValue.hi = N3.frac (370058112357) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (92514528089 : Int) * (274877906944 : Int) = (92514528089 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P06LogValue.lo) = N3.frac (92514528089) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (370058112357 : Int) * (1099511627776 : Int) = (370058112357 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P06LogValue.hi) = N3.frac (370058112357) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082P06AtanValue.lo = N3.frac (777867905209) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G004082P06AtanValue.hi = N3.frac (388933952605) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((92514528089 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-182363378855 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P06LogValue.lo) - (1 : Rat)) = N3.frac (-182363378855) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (69349917190329724589043613696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1744809914652075363441 : Int) * (-182363378855 : Int) * (69349917190329724589043613696000 : Int) = (-63637886299131327003040579888011 : Int) * 1261467645059924045000 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P06LogValue.lo) - (1 : Rat))) = N3.frac (-63637886299131327003040579888011) (69349917190329724589043613696000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2167184912197803893407612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (777867905209 : Int) * (2167184912197803893407612928 : Int) = (666474418853171754483046875 : Int) * 252293529011984809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082P06AtanValue.lo) = N3.frac (666474418853171754483046875) (2167184912197803893407612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (69349917190329724589043613696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2167184912197803893407612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (69349917190329724589043613696000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-63637886299131327003040579888011 : Int) * 2167184912197803893407612928 + (666474418853171754483046875 : Int) * 69349917190329724589043613696000) * (69349917190329724589043613696000 : Int) = (-42310704895829830859583079888011 : Int) * 69349917190329724589043613696000 * 2167184912197803893407612928 := rfl
  have hBridge57 : ((q11EdgeS003G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P06AtanValue.lo)) = N3.frac (-42310704895829830859583079888011) (69349917190329724589043613696000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((370058112357 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-729453515419 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P06LogValue.hi) - (1 : Rat)) = N3.frac (-729453515419) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1386998343806594491780872273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1744809914652075363441 : Int) * (-729453515419 : Int) * (1386998343806594491780872273920000 : Int) = (-1272757725980881730146159522396779 : Int) * 1261467645059924045000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P06LogValue.hi) - (1 : Rat))) = N3.frac (-1272757725980881730146159522396779) (1386998343806594491780872273920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1083592456098901946703806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (388933952605 : Int) * (1083592456098901946703806464 : Int) = (333237209427014275440234375 : Int) * 252293529011984809 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082P06AtanValue.hi) = N3.frac (333237209427014275440234375) (1083592456098901946703806464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1386998343806594491780872273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083592456098901946703806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1386998343806594491780872273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1272757725980881730146159522396779 : Int) * 1083592456098901946703806464 + (333237209427014275440234375 : Int) * 1386998343806594491780872273920000) * (1386998343806594491780872273920000 : Int) = (-846214097914303457582659522396779 : Int) * 1386998343806594491780872273920000 * 1083592456098901946703806464 := rfl
  have hBridge77 : ((q11EdgeS003G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P06AtanValue.hi)) = N3.frac (-846214097914303457582659522396779) (1386998343806594491780872273920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (69349917190329724589043613696000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-670817124190 : Int) * 69349917190329724589043613696000 ≤ (-42310704895829830859583079888011 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67800883978017065661594509246464 rfl
  have hInt80 : (-42310704895829830859583079888011 : Int) * 1099511627776 < ((-670817124190 : Int)+1) * 69349917190329724589043613696000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1549033212312658927449104449535 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P06AtanValue.lo))) = N3.frac (-670817124190) 1099511627776 := root129_rdn_cert (-670817124190 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1386998343806594491780872273920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-670817124187 : Int)-1) * 1386998343806594491780872273920000 < (-846214097914303457582659522396779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1103376646391199915489386347626495 rfl
  have hInt84 : (-846214097914303457582659522396779 : Int) * 1099511627776 ≤ (-670817124187 : Int) * 1386998343806594491780872273920000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 283621697415394576291485926293504 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P06AtanValue.hi))) = N3.frac (-670817124187) 1099511627776 := root129_rup_cert (-670817124187 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082P06.g.lo = N3.frac (-335408562095) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-670817124190 : Int) * 549755813888 = (-335408562095 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P06AtanValue.lo))) = q11EdgeS003G004082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082P06.g.hi = N3.frac (-670817124187) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-670817124187 : Int) * 1099511627776 = (-670817124187 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P06AtanValue.hi))) = q11EdgeS003G004082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082P06.l.lo = N3.frac (92514528089) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (92514528089 : Int) * 274877906944 = (92514528089 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P06LogValue.lo) = q11EdgeS003G004082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082P06.l.hi = N3.frac (370058112357) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (370058112357 : Int) * 1099511627776 = (370058112357 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P06LogValue.hi) = q11EdgeS003G004082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082P06.a.lo = N3.frac (777867905209) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (777867905209 : Int) * 549755813888 = (777867905209 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G004082P06AtanValue.lo = q11EdgeS003G004082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082P06.a.hi = N3.frac (388933952605) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (388933952605 : Int) * 274877906944 = (388933952605 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS003G004082P06AtanValue.hi = q11EdgeS003G004082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082P06_exact : edge (q11EdgeS003G004082X - pinnedEdge 6) q11EdgeS003G004082Y = q11EdgeS003G004082P06 := by
  rw [q11EdgeS003G004082P06U_exact]
  exact q11EdgeS003G004082P06AtU_exact

end Li2Lean.P0.Q11Data
end
