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
def q11EdgeS003G004082P04U : Rat := ((2060176825917056374691 : Rat) / 1261467645059924045000)
def q11EdgeS003G004082P04LogArgument : Rat := ((4319500400869111812035446866511399785345481 : Rat) / 1591300619533030512853638941169162025000000)
def q11EdgeS003G004082P04AtanArgument : Rat := ((2060176825917056374691 : Rat) / 274174847175000000000)
theorem q11EdgeS003G004082P04U_exact : q11EdgeS003G004082X - pinnedEdge 4 = q11EdgeS003G004082P04U := by
  have hBridge1 : q11EdgeS003G004082X = N3.frac (3006277559711999408441) (1261467645059924045000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006277559711999408441 : Int) * 32 - (24 : Int) * 1261467645059924045000) * (1261467645059924045000 : Int) = (2060176825917056374691 : Int) * 1261467645059924045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G004082X - pinnedEdge 4) = N3.frac (2060176825917056374691) (1261467645059924045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G004082P04U = N3.frac (2060176825917056374691) (1261467645059924045000) := rfl
  have hInt9 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2060176825917056374691 : Int) * 1261467645059924045000 = (2060176825917056374691 : Int) * 1261467645059924045000 := rfl
  have hBridge12 : (q11EdgeS003G004082X - pinnedEdge 4) = q11EdgeS003G004082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G004082P04LogArgument_exact : q11EdgeS003G004082P04U ^ 2 + q11EdgeS003G004082Y ^ 2 = q11EdgeS003G004082P04LogArgument := by
  have hBridge1 : q11EdgeS003G004082P04U = N3.frac (2060176825917056374691) (1261467645059924045000) := rfl
  have hInt2 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2060176825917056374691 : Int) * (2060176825917056374691 : Int) * (1591300619533030512853638941169162025000000 : Int) = (4244328554045677206554821866511399785345481 : Int) * 1261467645059924045000 * 1261467645059924045000 := rfl
  have hBridge6 : (q11EdgeS003G004082P04U * q11EdgeS003G004082P04U) = N3.frac (4244328554045677206554821866511399785345481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04U ^ 2) = (q11EdgeS003G004082P04U * q11EdgeS003G004082P04U) := pow_two q11EdgeS003G004082P04U
  have hBridge8 : (q11EdgeS003G004082P04U ^ 2) = N3.frac (4244328554045677206554821866511399785345481) (1591300619533030512853638941169162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4244328554045677206554821866511399785345481 : Int) * 63652024781321220514145557646766481 + (3006873872937384219225000000000000 : Int) * 1591300619533030512853638941169162025000000) * (1591300619533030512853638941169162025000000 : Int) = (4319500400869111812035446866511399785345481 : Int) * 1591300619533030512853638941169162025000000 * 63652024781321220514145557646766481 := rfl
  have hBridge21 : ((q11EdgeS003G004082P04U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = N3.frac (4319500400869111812035446866511399785345481) (1591300619533030512853638941169162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G004082P04LogArgument = N3.frac (4319500400869111812035446866511399785345481) (1591300619533030512853638941169162025000000) := rfl
  have hInt23 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4319500400869111812035446866511399785345481 : Int) * 1591300619533030512853638941169162025000000 = (4319500400869111812035446866511399785345481 : Int) * 1591300619533030512853638941169162025000000 := rfl
  have hBridge26 : ((q11EdgeS003G004082P04U ^ 2) + (q11EdgeS003G004082Y ^ 2)) = q11EdgeS003G004082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G004082P04AtanArgument_exact : q11EdgeS003G004082P04U / q11EdgeS003G004082Y = q11EdgeS003G004082P04AtanArgument := by
  have hBridge1 : q11EdgeS003G004082P04U = N3.frac (2060176825917056374691) (1261467645059924045000) := rfl
  have hBridge2 : q11EdgeS003G004082Y = N3.frac (54834969435000000) (252293529011984809) := rfl
  have hInt3 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (54834969435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2060176825917056374691 : Int) * 252293529011984809 * (274174847175000000000 : Int) = (2060176825917056374691 : Int) * 1261467645059924045000 * (54834969435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G004082P04U / q11EdgeS003G004082Y) = N3.frac (2060176825917056374691) (274174847175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G004082P04AtanArgument = N3.frac (2060176825917056374691) (274174847175000000000) := rfl
  have hInt10 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2060176825917056374691 : Int) * 274174847175000000000 = (2060176825917056374691 : Int) * 274174847175000000000 := rfl
  have hBridge13 : (q11EdgeS003G004082P04U / q11EdgeS003G004082Y) = q11EdgeS003G004082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G004082P04LogK : Int := 2
def q11EdgeS003G004082P04LogDown : Rat := ((746141373075 : Rat) / 1099511627776)
def q11EdgeS003G004082P04LogUp : Rat := ((186535343269 : Rat) / 274877906944)
def q11EdgeS003G004082P04LogY : Rat := ((-353370254701 : Rat) / 1845653000851)
theorem q11EdgeS003G004082P04LogK_exact : logRed q11EdgeS003G004082P04LogArgument = q11EdgeS003G004082P04LogK := by
  have hBridge1 : q11EdgeS003G004082P04LogArgument = N3.frac (4319500400869111812035446866511399785345481) (1591300619533030512853638941169162025000000) := rfl
  have hInt2 : (1591300619533030512853638941169162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (689985675423665972112557326988668487852921 : Int) * 4319500400869111812035446866511399785345481 + (-1872929203321161796687334773704705325910476 : Int) * 1591300619533030512853638941169162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G004082P04LogArgument.num = (4319500400869111812035446866511399785345481 : Int) ∧ q11EdgeS003G004082P04LogArgument.den = (1591300619533030512853638941169162025000000 : Nat) := N3.canonical hInt2 (689985675423665972112557326988668487852921) (-1872929203321161796687334773704705325910476) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4319500400869111812035446866511399785345481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4319500400869111812035446866511399785345481 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4319500400869111812035446866511399785345481 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (4319500400869111812035446866511399785345481 : Int) * 1 * (3182601239066061025707277882338324050000000 : Int) = (4319500400869111812035446866511399785345481 : Int) * 1591300619533030512853638941169162025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G004082P04LogArgument / pow2z (1 : Int)) = N3.frac (4319500400869111812035446866511399785345481) (3182601239066061025707277882338324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3182601239066061025707277882338324050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3182601239066061025707277882338324049999999 rfl
  have hInt41 : (4 : Int) * 3182601239066061025707277882338324050000000 < (4319500400869111812035446866511399785345481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228096246343091333277229070180903156036442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G004082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G004082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G004082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4319500400869111812035446866511399785345481 : Int) - (Nat.log2 1591300619533030512853638941169162025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G004082P04LogArgument (1) he hBridge42
theorem q11EdgeS003G004082P04LogDown_exact : rdn (q11EdgeS003G004082P04LogArgument / pow2z q11EdgeS003G004082P04LogK) = q11EdgeS003G004082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G004082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P04LogArgument = N3.frac (4319500400869111812035446866511399785345481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6365202478132122051414555764676648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4319500400869111812035446866511399785345481 : Int) * 1 * (6365202478132122051414555764676648100000000 : Int) = (4319500400869111812035446866511399785345481 : Int) * 1591300619533030512853638941169162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P04LogArgument / pow2z q11EdgeS003G004082P04LogK) = N3.frac (4319500400869111812035446866511399785345481) (6365202478132122051414555764676648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6365202478132122051414555764676648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (746141373075 : Int) * 6365202478132122051414555764676648100000000 ≤ (4319500400869111812035446866511399785345481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4787444864500747712516963722916897335680256 rfl
  have hInt18 : (4319500400869111812035446866511399785345481 : Int) * 1099511627776 < ((746141373075 : Int)+1) * 6365202478132122051414555764676648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1577757613631374338897592041759750764319743 rfl
  have hBridge19 : (rdn (q11EdgeS003G004082P04LogArgument / pow2z q11EdgeS003G004082P04LogK)) = N3.frac (746141373075) 1099511627776 := root129_rdn_cert (746141373075 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P04LogDown = N3.frac (746141373075) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746141373075 : Int) * 1099511627776 = (746141373075 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G004082P04LogArgument / pow2z q11EdgeS003G004082P04LogK)) = q11EdgeS003G004082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P04LogUp_exact : rup (q11EdgeS003G004082P04LogArgument / pow2z q11EdgeS003G004082P04LogK) = q11EdgeS003G004082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G004082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G004082P04LogK]
  have hBridge8 : pow2z q11EdgeS003G004082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P04LogArgument = N3.frac (4319500400869111812035446866511399785345481) (1591300619533030512853638941169162025000000) := rfl
  have hInt10 : (1591300619533030512853638941169162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6365202478132122051414555764676648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4319500400869111812035446866511399785345481 : Int) * 1 * (6365202478132122051414555764676648100000000 : Int) = (4319500400869111812035446866511399785345481 : Int) * 1591300619533030512853638941169162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P04LogArgument / pow2z q11EdgeS003G004082P04LogK) = N3.frac (4319500400869111812035446866511399785345481) (6365202478132122051414555764676648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6365202478132122051414555764676648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((746141373076 : Int)-1) * 6365202478132122051414555764676648100000000 < (4319500400869111812035446866511399785345481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4787444864500747712516963722916897335680255 rfl
  have hInt18 : (4319500400869111812035446866511399785345481 : Int) * 1099511627776 ≤ (746141373076 : Int) * 6365202478132122051414555764676648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1577757613631374338897592041759750764319744 rfl
  have hBridge19 : (rup (q11EdgeS003G004082P04LogArgument / pow2z q11EdgeS003G004082P04LogK)) = N3.frac (746141373076) 1099511627776 := root129_rup_cert (746141373076 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G004082P04LogUp = N3.frac (186535343269) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (746141373076 : Int) * 274877906944 = (186535343269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G004082P04LogArgument / pow2z q11EdgeS003G004082P04LogK)) = q11EdgeS003G004082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G004082P04LogY_exact : logCoordinate q11EdgeS003G004082P04LogDown = q11EdgeS003G004082P04LogY := by
  have hBridge1 : q11EdgeS003G004082P04LogDown = N3.frac (746141373075) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((746141373075 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-353370254701 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G004082P04LogDown - (1 : Rat)) = N3.frac (-353370254701) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((746141373075 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1845653000851 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G004082P04LogDown + (1 : Rat)) = N3.frac (1845653000851) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-353370254701 : Int) * 1099511627776 * (1845653000851 : Int) = (-353370254701 : Int) * 1099511627776 * (1845653000851 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G004082P04LogDown - (1 : Rat)) / (q11EdgeS003G004082P04LogDown + (1 : Rat))) = N3.frac (-353370254701) (1845653000851) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G004082P04LogDown = ((q11EdgeS003G004082P04LogDown - (1 : Rat)) / (q11EdgeS003G004082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G004082P04LogDown = N3.frac (-353370254701) (1845653000851) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hInt23 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-353370254701 : Int) * 1845653000851 = (-353370254701 : Int) * 1845653000851 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G004082P04LogDown = q11EdgeS003G004082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G004082P04LogH0 : Rat := ((1609150597510435201163470356793169947300345585309669124503837555361738773167904624247012525305853778662784416804213140236757708 : Rat) / 1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465)
def q11EdgeS003G004082P04LogH1 : Rat := ((159031349016880920592192612655965610746134764089863460314509178988543377593894815798547195203501215043 : Rat) / 466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465)
def q11EdgeS003G004082P04LogH2 : Rat := ((28130922981452241783129298876015298618257672525716929176783366714413335022688 : Rat) / 136963093892308735812167304025139589557887420897110779589921559670782145862465)
def q11EdgeS003G004082P04LogH3 : Rat := ((1182511457506912280172858616507256517324305549833439 : Rat) / 8041432988469754527906715911523313118049331608261893)
def q11EdgeS003G004082P04LogH4 : Rat := ((38594619827220361987360820 : Rat) / 337237064955479839265695899)
def q11EdgeS003G004082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P04LogP1 : Rat := ((124870536907449612599401 : Rat) / 3406434999550301406724201)
def q11EdgeS003G004082P04LogP2 : Rat := ((15592650987554735860023911704674954124105558801 : Rat) / 11603799406161261945031336091664232493577679088401)
def q11EdgeS003G004082P04LogP3 : Rat := ((1947062700626434294233819306911916443616210053791648693953631262878201 : Rat) / 39527588424908726064117548059203344749751059421965592955244317365305092601)
def q11EdgeS003G004082P04LogP4 : Rat := ((243130764819691679479960013245398020834942949023811323181420553563255315880130033308468557601 : Rat) / 134648160658428455359956050198594854784027069630026152837543763340380283052400840356561810372736801)
def q11EdgeS003G004082P04LogP5 : Rat := ((30359869141753761718028096179926038562017300265565710908812212334868619064869064087656558955966435140356462706597001 : Rat) / 458670207091942646898822829830281010280261255473019583500042716213250338623069330860884685651121120902783064291988570021001)
def q11EdgeS003G004082P04LogP6 : Rat := ((3791053160170703696999409227048312686716094285577617167791261198787018100801110129567845673995789451037842477141653065221258500610560996401 : Rat) / 1562430246688978303482025531940066163251037513025221770307051779844264864216749929746631658594481555227814235251022096699286073975807714225184945201)
theorem q11EdgeS003G004082P04LogH6_exact : hsum (q11EdgeS003G004082P04LogY ^ 2) 6 0 = q11EdgeS003G004082P04LogH6 := by
  have hBridge1 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hInt2 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353370254701 : Int) * (-353370254701 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1845653000851 * 1845653000851 := rfl
  have hBridge6 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04LogY ^ 2) = (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) := pow_two q11EdgeS003G004082P04LogY
  have hBridge8 : (q11EdgeS003G004082P04LogY ^ 2) = N3.frac (124870536907449612599401) (3406434999550301406724201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G004082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G004082P04LogH5_exact : hsum (q11EdgeS003G004082P04LogY ^ 2) 5 1 = q11EdgeS003G004082P04LogH5 := by
  have hBridge1 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hInt2 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353370254701 : Int) * (-353370254701 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1845653000851 * 1845653000851 := rfl
  have hBridge6 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04LogY ^ 2) = (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) := pow_two q11EdgeS003G004082P04LogY
  have hBridge8 : (q11EdgeS003G004082P04LogY ^ 2) = N3.frac (124870536907449612599401) (3406434999550301406724201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124870536907449612599401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3406434999550301406724201 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH6)) = q11EdgeS003G004082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P04LogY ^ 2) 5 0 q11EdgeS003G004082P04LogH6 q11EdgeS003G004082P04LogH5 q11EdgeS003G004082P04LogH6_exact hBridge32
theorem q11EdgeS003G004082P04LogH4_exact : hsum (q11EdgeS003G004082P04LogY ^ 2) 4 2 = q11EdgeS003G004082P04LogH4 := by
  have hBridge1 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hInt2 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353370254701 : Int) * (-353370254701 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1845653000851 * 1845653000851 := rfl
  have hBridge6 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04LogY ^ 2) = (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) := pow_two q11EdgeS003G004082P04LogY
  have hBridge8 : (q11EdgeS003G004082P04LogY ^ 2) = N3.frac (124870536907449612599401) (3406434999550301406724201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P04LogH4 = N3.frac (38594619827220361987360820) (337237064955479839265695899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (37470784995053315473966211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124870536907449612599401 : Int) * (1 : Int) * (37470784995053315473966211 : Int) = (124870536907449612599401 : Int) * 3406434999550301406724201 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH5) = N3.frac (124870536907449612599401) (37470784995053315473966211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37470784995053315473966211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (337237064955479839265695899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 37470784995053315473966211 + (124870536907449612599401 : Int) * 9) * (337237064955479839265695899 : Int) = (38594619827220361987360820 : Int) * 9 * 37470784995053315473966211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH5)) = N3.frac (38594619827220361987360820) (337237064955479839265695899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (337237064955479839265695899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (337237064955479839265695899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38594619827220361987360820 : Int) * 337237064955479839265695899 = (38594619827220361987360820 : Int) * 337237064955479839265695899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH5)) = q11EdgeS003G004082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P04LogY ^ 2) 4 1 q11EdgeS003G004082P04LogH5 q11EdgeS003G004082P04LogH4 q11EdgeS003G004082P04LogH5_exact hBridge32
theorem q11EdgeS003G004082P04LogH3_exact : hsum (q11EdgeS003G004082P04LogY ^ 2) 3 3 = q11EdgeS003G004082P04LogH3 := by
  have hBridge1 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hInt2 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353370254701 : Int) * (-353370254701 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1845653000851 * 1845653000851 := rfl
  have hBridge6 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04LogY ^ 2) = (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) := pow_two q11EdgeS003G004082P04LogY
  have hBridge8 : (q11EdgeS003G004082P04LogY ^ 2) = N3.frac (124870536907449612599401) (3406434999550301406724201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P04LogH3 = N3.frac (1182511457506912280172858616507256517324305549833439) (8041432988469754527906715911523313118049331608261893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P04LogH4 = N3.frac (38594619827220361987360820) (337237064955479839265695899) := rfl
  have hInt19 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (337237064955479839265695899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1148776141209964932558102273074759016864190229751699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124870536907449612599401 : Int) * (38594619827220361987360820 : Int) * (1148776141209964932558102273074759016864190229751699 : Int) = (4819330899563906802108049061785357208587902868820 : Int) * 3406434999550301406724201 * 337237064955479839265695899 := rfl
  have hBridge23 : ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH4) = N3.frac (4819330899563906802108049061785357208587902868820) (1148776141209964932558102273074759016864190229751699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1148776141209964932558102273074759016864190229751699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8041432988469754527906715911523313118049331608261893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1148776141209964932558102273074759016864190229751699 + (4819330899563906802108049061785357208587902868820 : Int) * 7) * (8041432988469754527906715911523313118049331608261893 : Int) = (1182511457506912280172858616507256517324305549833439 : Int) * 7 * 1148776141209964932558102273074759016864190229751699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH4)) = N3.frac (1182511457506912280172858616507256517324305549833439) (8041432988469754527906715911523313118049331608261893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8041432988469754527906715911523313118049331608261893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8041432988469754527906715911523313118049331608261893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1182511457506912280172858616507256517324305549833439 : Int) * 8041432988469754527906715911523313118049331608261893 = (1182511457506912280172858616507256517324305549833439 : Int) * 8041432988469754527906715911523313118049331608261893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH4)) = q11EdgeS003G004082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P04LogY ^ 2) 3 2 q11EdgeS003G004082P04LogH4 q11EdgeS003G004082P04LogH3 q11EdgeS003G004082P04LogH4_exact hBridge32
theorem q11EdgeS003G004082P04LogH2_exact : hsum (q11EdgeS003G004082P04LogY ^ 2) 2 4 = q11EdgeS003G004082P04LogH2 := by
  have hBridge1 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hInt2 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353370254701 : Int) * (-353370254701 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1845653000851 * 1845653000851 := rfl
  have hBridge6 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04LogY ^ 2) = (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) := pow_two q11EdgeS003G004082P04LogY
  have hBridge8 : (q11EdgeS003G004082P04LogY ^ 2) = N3.frac (124870536907449612599401) (3406434999550301406724201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P04LogH2 = N3.frac (28130922981452241783129298876015298618257672525716929176783366714413335022688) (136963093892308735812167304025139589557887420897110779589921559670782145862465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P04LogH3 = N3.frac (1182511457506912280172858616507256517324305549833439) (8041432988469754527906715911523313118049331608261893) := rfl
  have hInt19 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8041432988469754527906715911523313118049331608261893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (27392618778461747162433460805027917911577484179422155917984311934156429172493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124870536907449612599401 : Int) * (1182511457506912280172858616507256517324305549833439 : Int) * (27392618778461747162433460805027917911577484179422155917984311934156429172493 : Int) = (147660840598098924139167614197476141336037669258954651759810956051381170039 : Int) * 3406434999550301406724201 * 8041432988469754527906715911523313118049331608261893 := rfl
  have hBridge23 : ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH3) = N3.frac (147660840598098924139167614197476141336037669258954651759810956051381170039) (27392618778461747162433460805027917911577484179422155917984311934156429172493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (27392618778461747162433460805027917911577484179422155917984311934156429172493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (136963093892308735812167304025139589557887420897110779589921559670782145862465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 27392618778461747162433460805027917911577484179422155917984311934156429172493 + (147660840598098924139167614197476141336037669258954651759810956051381170039 : Int) * 5) * (136963093892308735812167304025139589557887420897110779589921559670782145862465 : Int) = (28130922981452241783129298876015298618257672525716929176783366714413335022688 : Int) * 5 * 27392618778461747162433460805027917911577484179422155917984311934156429172493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH3)) = N3.frac (28130922981452241783129298876015298618257672525716929176783366714413335022688) (136963093892308735812167304025139589557887420897110779589921559670782145862465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (136963093892308735812167304025139589557887420897110779589921559670782145862465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (136963093892308735812167304025139589557887420897110779589921559670782145862465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28130922981452241783129298876015298618257672525716929176783366714413335022688 : Int) * 136963093892308735812167304025139589557887420897110779589921559670782145862465 = (28130922981452241783129298876015298618257672525716929176783366714413335022688 : Int) * 136963093892308735812167304025139589557887420897110779589921559670782145862465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH3)) = q11EdgeS003G004082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P04LogY ^ 2) 2 3 q11EdgeS003G004082P04LogH3 q11EdgeS003G004082P04LogH2 q11EdgeS003G004082P04LogH3_exact hBridge32
theorem q11EdgeS003G004082P04LogH1_exact : hsum (q11EdgeS003G004082P04LogY ^ 2) 1 5 = q11EdgeS003G004082P04LogH1 := by
  have hBridge1 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hInt2 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353370254701 : Int) * (-353370254701 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1845653000851 * 1845653000851 := rfl
  have hBridge6 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04LogY ^ 2) = (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) := pow_two q11EdgeS003G004082P04LogY
  have hBridge8 : (q11EdgeS003G004082P04LogY ^ 2) = N3.frac (124870536907449612599401) (3406434999550301406724201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P04LogH1 = N3.frac (159031349016880920592192612655965610746134764089863460314509178988543377593894815798547195203501215043) (466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P04LogH2 = N3.frac (28130922981452241783129298876015298618257672525716929176783366714413335022688) (136963093892308735812167304025139589557887420897110779589921559670782145862465) := rfl
  have hInt19 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (136963093892308735812167304025139589557887420897110779589921559670782145862465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124870536907449612599401 : Int) * (28130922981452241783129298876015298618257672525716929176783366714413335022688 : Int) * (466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465 : Int) = (3512723456396054651443374676588553470583498667183253787146132330404150668371845186718304222990209888 : Int) * 3406434999550301406724201 * 136963093892308735812167304025139589557887420897110779589921559670782145862465 := rfl
  have hBridge23 : ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH2) = N3.frac (3512723456396054651443374676588553470583498667183253787146132330404150668371845186718304222990209888) (466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465 + (3512723456396054651443374676588553470583498667183253787146132330404150668371845186718304222990209888 : Int) * 3) * (466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465 : Int) = (159031349016880920592192612655965610746134764089863460314509178988543377593894815798547195203501215043 : Int) * 3 * 466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH2)) = N3.frac (159031349016880920592192612655965610746134764089863460314509178988543377593894815798547195203501215043) (466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159031349016880920592192612655965610746134764089863460314509178988543377593894815798547195203501215043 : Int) * 466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465 = (159031349016880920592192612655965610746134764089863460314509178988543377593894815798547195203501215043 : Int) * 466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH2)) = q11EdgeS003G004082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P04LogY ^ 2) 1 4 q11EdgeS003G004082P04LogH2 q11EdgeS003G004082P04LogH1 q11EdgeS003G004082P04LogH2_exact hBridge32
theorem q11EdgeS003G004082P04LogH0_exact : hsum (q11EdgeS003G004082P04LogY ^ 2) 0 6 = q11EdgeS003G004082P04LogH0 := by
  have hBridge1 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hInt2 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-353370254701 : Int) * (-353370254701 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1845653000851 * 1845653000851 := rfl
  have hBridge6 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04LogY ^ 2) = (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) := pow_two q11EdgeS003G004082P04LogY
  have hBridge8 : (q11EdgeS003G004082P04LogY ^ 2) = N3.frac (124870536907449612599401) (3406434999550301406724201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G004082P04LogH0 = N3.frac (1609150597510435201163470356793169947300345585309669124503837555361738773167904624247012525305853778662784416804213140236757708) (1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G004082P04LogH1 = N3.frac (159031349016880920592192612655965610746134764089863460314509178988543377593894815798547195203501215043) (466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465) := rfl
  have hInt19 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (124870536907449612599401 : Int) * (159031349016880920592192612655965610746134764089863460314509178988543377593894815798547195203501215043 : Int) * (1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465 : Int) = (19858329936853929659049251431246246679240335095656267676189543682826349838969392814047089524719094734641099032472745113989243 : Int) * 3406434999550301406724201 * 466555876681454597822247713938131171826653796268040619582089139974417680776568911835486672941533015465 := rfl
  have hBridge23 : ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH1) = N3.frac (19858329936853929659049251431246246679240335095656267676189543682826349838969392814047089524719094734641099032472745113989243) (1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465 + (19858329936853929659049251431246246679240335095656267676189543682826349838969392814047089524719094734641099032472745113989243 : Int) * 1) * (1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465 : Int) = (1609150597510435201163470356793169947300345585309669124503837555361738773167904624247012525305853778662784416804213140236757708 : Int) * 1 * 1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH1)) = N3.frac (1609150597510435201163470356793169947300345585309669124503837555361738773167904624247012525305853778662784416804213140236757708) (1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1609150597510435201163470356793169947300345585309669124503837555361738773167904624247012525305853778662784416804213140236757708 : Int) * 1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465 = (1609150597510435201163470356793169947300345585309669124503837555361738773167904624247012525305853778662784416804213140236757708 : Int) * 1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G004082P04LogY ^ 2) * q11EdgeS003G004082P04LogH1)) = q11EdgeS003G004082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G004082P04LogY ^ 2) 0 5 q11EdgeS003G004082P04LogH1 q11EdgeS003G004082P04LogH0 q11EdgeS003G004082P04LogH1_exact hBridge32
theorem q11EdgeS003G004082P04LogP0_exact : (q11EdgeS003G004082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P04LogP0 := by
  have hBridge1 : q11EdgeS003G004082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G004082P04LogP1_exact : (q11EdgeS003G004082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P04LogP1 := by
  have hBridge1 : q11EdgeS003G004082P04LogP1 = N3.frac (124870536907449612599401) (3406434999550301406724201) := rfl
  have hBridge2 : q11EdgeS003G004082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hInt4 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353370254701 : Int) * (-353370254701 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1845653000851 * 1845653000851 := rfl
  have hBridge8 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P04LogY ^ 2) = (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) := pow_two q11EdgeS003G004082P04LogY
  have hBridge10 : (q11EdgeS003G004082P04LogY ^ 2) = N3.frac (124870536907449612599401) (3406434999550301406724201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (124870536907449612599401 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1 * 3406434999550301406724201 := rfl
  have hBridge15 : (q11EdgeS003G004082P04LogP0 * (q11EdgeS003G004082P04LogY ^ 2)) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124870536907449612599401 : Int) * 3406434999550301406724201 = (124870536907449612599401 : Int) * 3406434999550301406724201 := rfl
  have hBridge19 : (q11EdgeS003G004082P04LogP0 * (q11EdgeS003G004082P04LogY ^ 2)) = q11EdgeS003G004082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P04LogY ^ 2) 0 q11EdgeS003G004082P04LogP0 q11EdgeS003G004082P04LogP1 q11EdgeS003G004082P04LogP0_exact hBridge19
theorem q11EdgeS003G004082P04LogP2_exact : (q11EdgeS003G004082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P04LogP2 := by
  have hBridge1 : q11EdgeS003G004082P04LogP2 = N3.frac (15592650987554735860023911704674954124105558801) (11603799406161261945031336091664232493577679088401) := rfl
  have hBridge2 : q11EdgeS003G004082P04LogP1 = N3.frac (124870536907449612599401) (3406434999550301406724201) := rfl
  have hBridge3 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hInt4 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353370254701 : Int) * (-353370254701 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1845653000851 * 1845653000851 := rfl
  have hBridge8 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P04LogY ^ 2) = (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) := pow_two q11EdgeS003G004082P04LogY
  have hBridge10 : (q11EdgeS003G004082P04LogY ^ 2) = N3.frac (124870536907449612599401) (3406434999550301406724201) := hBridge9.trans hBridge8
  have hInt11 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11603799406161261945031336091664232493577679088401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124870536907449612599401 : Int) * (124870536907449612599401 : Int) * (11603799406161261945031336091664232493577679088401 : Int) = (15592650987554735860023911704674954124105558801 : Int) * 3406434999550301406724201 * 3406434999550301406724201 := rfl
  have hBridge15 : (q11EdgeS003G004082P04LogP1 * (q11EdgeS003G004082P04LogY ^ 2)) = N3.frac (15592650987554735860023911704674954124105558801) (11603799406161261945031336091664232493577679088401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11603799406161261945031336091664232493577679088401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11603799406161261945031336091664232493577679088401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15592650987554735860023911704674954124105558801 : Int) * 11603799406161261945031336091664232493577679088401 = (15592650987554735860023911704674954124105558801 : Int) * 11603799406161261945031336091664232493577679088401 := rfl
  have hBridge19 : (q11EdgeS003G004082P04LogP1 * (q11EdgeS003G004082P04LogY ^ 2)) = q11EdgeS003G004082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P04LogY ^ 2) 1 q11EdgeS003G004082P04LogP1 q11EdgeS003G004082P04LogP2 q11EdgeS003G004082P04LogP1_exact hBridge19
theorem q11EdgeS003G004082P04LogP3_exact : (q11EdgeS003G004082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P04LogP3 := by
  have hBridge1 : q11EdgeS003G004082P04LogP3 = N3.frac (1947062700626434294233819306911916443616210053791648693953631262878201) (39527588424908726064117548059203344749751059421965592955244317365305092601) := rfl
  have hBridge2 : q11EdgeS003G004082P04LogP2 = N3.frac (15592650987554735860023911704674954124105558801) (11603799406161261945031336091664232493577679088401) := rfl
  have hBridge3 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hInt4 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353370254701 : Int) * (-353370254701 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1845653000851 * 1845653000851 := rfl
  have hBridge8 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P04LogY ^ 2) = (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) := pow_two q11EdgeS003G004082P04LogY
  have hBridge10 : (q11EdgeS003G004082P04LogY ^ 2) = N3.frac (124870536907449612599401) (3406434999550301406724201) := hBridge9.trans hBridge8
  have hInt11 : (11603799406161261945031336091664232493577679088401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (39527588424908726064117548059203344749751059421965592955244317365305092601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15592650987554735860023911704674954124105558801 : Int) * (124870536907449612599401 : Int) * (39527588424908726064117548059203344749751059421965592955244317365305092601 : Int) = (1947062700626434294233819306911916443616210053791648693953631262878201 : Int) * 11603799406161261945031336091664232493577679088401 * 3406434999550301406724201 := rfl
  have hBridge15 : (q11EdgeS003G004082P04LogP2 * (q11EdgeS003G004082P04LogY ^ 2)) = N3.frac (1947062700626434294233819306911916443616210053791648693953631262878201) (39527588424908726064117548059203344749751059421965592955244317365305092601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (39527588424908726064117548059203344749751059421965592955244317365305092601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (39527588424908726064117548059203344749751059421965592955244317365305092601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1947062700626434294233819306911916443616210053791648693953631262878201 : Int) * 39527588424908726064117548059203344749751059421965592955244317365305092601 = (1947062700626434294233819306911916443616210053791648693953631262878201 : Int) * 39527588424908726064117548059203344749751059421965592955244317365305092601 := rfl
  have hBridge19 : (q11EdgeS003G004082P04LogP2 * (q11EdgeS003G004082P04LogY ^ 2)) = q11EdgeS003G004082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P04LogY ^ 2) 2 q11EdgeS003G004082P04LogP2 q11EdgeS003G004082P04LogP3 q11EdgeS003G004082P04LogP2_exact hBridge19
theorem q11EdgeS003G004082P04LogP4_exact : (q11EdgeS003G004082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P04LogP4 := by
  have hBridge1 : q11EdgeS003G004082P04LogP4 = N3.frac (243130764819691679479960013245398020834942949023811323181420553563255315880130033308468557601) (134648160658428455359956050198594854784027069630026152837543763340380283052400840356561810372736801) := rfl
  have hBridge2 : q11EdgeS003G004082P04LogP3 = N3.frac (1947062700626434294233819306911916443616210053791648693953631262878201) (39527588424908726064117548059203344749751059421965592955244317365305092601) := rfl
  have hBridge3 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hInt4 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353370254701 : Int) * (-353370254701 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1845653000851 * 1845653000851 := rfl
  have hBridge8 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P04LogY ^ 2) = (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) := pow_two q11EdgeS003G004082P04LogY
  have hBridge10 : (q11EdgeS003G004082P04LogY ^ 2) = N3.frac (124870536907449612599401) (3406434999550301406724201) := hBridge9.trans hBridge8
  have hInt11 : (39527588424908726064117548059203344749751059421965592955244317365305092601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (134648160658428455359956050198594854784027069630026152837543763340380283052400840356561810372736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1947062700626434294233819306911916443616210053791648693953631262878201 : Int) * (124870536907449612599401 : Int) * (134648160658428455359956050198594854784027069630026152837543763340380283052400840356561810372736801 : Int) = (243130764819691679479960013245398020834942949023811323181420553563255315880130033308468557601 : Int) * 39527588424908726064117548059203344749751059421965592955244317365305092601 * 3406434999550301406724201 := rfl
  have hBridge15 : (q11EdgeS003G004082P04LogP3 * (q11EdgeS003G004082P04LogY ^ 2)) = N3.frac (243130764819691679479960013245398020834942949023811323181420553563255315880130033308468557601) (134648160658428455359956050198594854784027069630026152837543763340380283052400840356561810372736801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (134648160658428455359956050198594854784027069630026152837543763340380283052400840356561810372736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (134648160658428455359956050198594854784027069630026152837543763340380283052400840356561810372736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (243130764819691679479960013245398020834942949023811323181420553563255315880130033308468557601 : Int) * 134648160658428455359956050198594854784027069630026152837543763340380283052400840356561810372736801 = (243130764819691679479960013245398020834942949023811323181420553563255315880130033308468557601 : Int) * 134648160658428455359956050198594854784027069630026152837543763340380283052400840356561810372736801 := rfl
  have hBridge19 : (q11EdgeS003G004082P04LogP3 * (q11EdgeS003G004082P04LogY ^ 2)) = q11EdgeS003G004082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P04LogY ^ 2) 3 q11EdgeS003G004082P04LogP3 q11EdgeS003G004082P04LogP4 q11EdgeS003G004082P04LogP3_exact hBridge19
theorem q11EdgeS003G004082P04LogP5_exact : (q11EdgeS003G004082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P04LogP5 := by
  have hBridge1 : q11EdgeS003G004082P04LogP5 = N3.frac (30359869141753761718028096179926038562017300265565710908812212334868619064869064087656558955966435140356462706597001) (458670207091942646898822829830281010280261255473019583500042716213250338623069330860884685651121120902783064291988570021001) := rfl
  have hBridge2 : q11EdgeS003G004082P04LogP4 = N3.frac (243130764819691679479960013245398020834942949023811323181420553563255315880130033308468557601) (134648160658428455359956050198594854784027069630026152837543763340380283052400840356561810372736801) := rfl
  have hBridge3 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hInt4 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353370254701 : Int) * (-353370254701 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1845653000851 * 1845653000851 := rfl
  have hBridge8 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P04LogY ^ 2) = (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) := pow_two q11EdgeS003G004082P04LogY
  have hBridge10 : (q11EdgeS003G004082P04LogY ^ 2) = N3.frac (124870536907449612599401) (3406434999550301406724201) := hBridge9.trans hBridge8
  have hInt11 : (134648160658428455359956050198594854784027069630026152837543763340380283052400840356561810372736801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (458670207091942646898822829830281010280261255473019583500042716213250338623069330860884685651121120902783064291988570021001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (243130764819691679479960013245398020834942949023811323181420553563255315880130033308468557601 : Int) * (124870536907449612599401 : Int) * (458670207091942646898822829830281010280261255473019583500042716213250338623069330860884685651121120902783064291988570021001 : Int) = (30359869141753761718028096179926038562017300265565710908812212334868619064869064087656558955966435140356462706597001 : Int) * 134648160658428455359956050198594854784027069630026152837543763340380283052400840356561810372736801 * 3406434999550301406724201 := rfl
  have hBridge15 : (q11EdgeS003G004082P04LogP4 * (q11EdgeS003G004082P04LogY ^ 2)) = N3.frac (30359869141753761718028096179926038562017300265565710908812212334868619064869064087656558955966435140356462706597001) (458670207091942646898822829830281010280261255473019583500042716213250338623069330860884685651121120902783064291988570021001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (458670207091942646898822829830281010280261255473019583500042716213250338623069330860884685651121120902783064291988570021001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458670207091942646898822829830281010280261255473019583500042716213250338623069330860884685651121120902783064291988570021001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30359869141753761718028096179926038562017300265565710908812212334868619064869064087656558955966435140356462706597001 : Int) * 458670207091942646898822829830281010280261255473019583500042716213250338623069330860884685651121120902783064291988570021001 = (30359869141753761718028096179926038562017300265565710908812212334868619064869064087656558955966435140356462706597001 : Int) * 458670207091942646898822829830281010280261255473019583500042716213250338623069330860884685651121120902783064291988570021001 := rfl
  have hBridge19 : (q11EdgeS003G004082P04LogP4 * (q11EdgeS003G004082P04LogY ^ 2)) = q11EdgeS003G004082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P04LogY ^ 2) 4 q11EdgeS003G004082P04LogP4 q11EdgeS003G004082P04LogP5 q11EdgeS003G004082P04LogP4_exact hBridge19
theorem q11EdgeS003G004082P04LogP6_exact : (q11EdgeS003G004082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P04LogP6 := by
  have hBridge1 : q11EdgeS003G004082P04LogP6 = N3.frac (3791053160170703696999409227048312686716094285577617167791261198787018100801110129567845673995789451037842477141653065221258500610560996401) (1562430246688978303482025531940066163251037513025221770307051779844264864216749929746631658594481555227814235251022096699286073975807714225184945201) := rfl
  have hBridge2 : q11EdgeS003G004082P04LogP5 = N3.frac (30359869141753761718028096179926038562017300265565710908812212334868619064869064087656558955966435140356462706597001) (458670207091942646898822829830281010280261255473019583500042716213250338623069330860884685651121120902783064291988570021001) := rfl
  have hBridge3 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hInt4 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-353370254701 : Int) * (-353370254701 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1845653000851 * 1845653000851 := rfl
  have hBridge8 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P04LogY ^ 2) = (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) := pow_two q11EdgeS003G004082P04LogY
  have hBridge10 : (q11EdgeS003G004082P04LogY ^ 2) = N3.frac (124870536907449612599401) (3406434999550301406724201) := hBridge9.trans hBridge8
  have hInt11 : (458670207091942646898822829830281010280261255473019583500042716213250338623069330860884685651121120902783064291988570021001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1562430246688978303482025531940066163251037513025221770307051779844264864216749929746631658594481555227814235251022096699286073975807714225184945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30359869141753761718028096179926038562017300265565710908812212334868619064869064087656558955966435140356462706597001 : Int) * (124870536907449612599401 : Int) * (1562430246688978303482025531940066163251037513025221770307051779844264864216749929746631658594481555227814235251022096699286073975807714225184945201 : Int) = (3791053160170703696999409227048312686716094285577617167791261198787018100801110129567845673995789451037842477141653065221258500610560996401 : Int) * 458670207091942646898822829830281010280261255473019583500042716213250338623069330860884685651121120902783064291988570021001 * 3406434999550301406724201 := rfl
  have hBridge15 : (q11EdgeS003G004082P04LogP5 * (q11EdgeS003G004082P04LogY ^ 2)) = N3.frac (3791053160170703696999409227048312686716094285577617167791261198787018100801110129567845673995789451037842477141653065221258500610560996401) (1562430246688978303482025531940066163251037513025221770307051779844264864216749929746631658594481555227814235251022096699286073975807714225184945201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1562430246688978303482025531940066163251037513025221770307051779844264864216749929746631658594481555227814235251022096699286073975807714225184945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1562430246688978303482025531940066163251037513025221770307051779844264864216749929746631658594481555227814235251022096699286073975807714225184945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3791053160170703696999409227048312686716094285577617167791261198787018100801110129567845673995789451037842477141653065221258500610560996401 : Int) * 1562430246688978303482025531940066163251037513025221770307051779844264864216749929746631658594481555227814235251022096699286073975807714225184945201 = (3791053160170703696999409227048312686716094285577617167791261198787018100801110129567845673995789451037842477141653065221258500610560996401 : Int) * 1562430246688978303482025531940066163251037513025221770307051779844264864216749929746631658594481555227814235251022096699286073975807714225184945201 := rfl
  have hBridge19 : (q11EdgeS003G004082P04LogP5 * (q11EdgeS003G004082P04LogY ^ 2)) = q11EdgeS003G004082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P04LogY ^ 2) 5 q11EdgeS003G004082P04LogP5 q11EdgeS003G004082P04LogP6 q11EdgeS003G004082P04LogP5_exact hBridge19
def q11EdgeS003G004082P04LogPositive : QI := ⟨((1097959189013 : Rat) / 1099511627776), ((34311224723 : Rat) / 34359738368)⟩
theorem q11EdgeS003G004082P04LogPositive_exact : logPos q11EdgeS003G004082P04LogArgument q11EdgeS003G004082P04LogK = q11EdgeS003G004082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G004082P04LogArgument q11EdgeS003G004082P04LogK q11EdgeS003G004082P04LogDown q11EdgeS003G004082P04LogUp q11EdgeS003G004082P04LogY q11EdgeS003G004082P04LogH0 q11EdgeS003G004082P04LogP6 q11EdgeS003G004082P04LogPositive
    q11EdgeS003G004082P04LogDown_exact q11EdgeS003G004082P04LogUp_exact q11EdgeS003G004082P04LogY_exact q11EdgeS003G004082P04LogH0_exact q11EdgeS003G004082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P04LogDown = N3.frac (746141373075) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082P04LogUp = N3.frac (186535343269) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G004082P04LogY = N3.frac (-353370254701) (1845653000851) := rfl
  have hBridge7 : q11EdgeS003G004082P04LogH0 = N3.frac (1609150597510435201163470356793169947300345585309669124503837555361738773167904624247012525305853778662784416804213140236757708) (1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465) := rfl
  have hBridge8 : q11EdgeS003G004082P04LogP6 = N3.frac (3791053160170703696999409227048312686716094285577617167791261198787018100801110129567845673995789451037842477141653065221258500610560996401) (1562430246688978303482025531940066163251037513025221770307051779844264864216749929746631658594481555227814235251022096699286073975807714225184945201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (746141373075 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 746141373074 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G004082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1845653000851 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1845653000850 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-353370254701 : Int) * 1 < (0 : Int) * 1845653000851 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 353370254700 rfl
  have hBridge16 : q11EdgeS003G004082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G004082P04LogY) = N3.frac (353370254701) (1845653000851) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-353370254701) (1845653000851))
  have hInt18 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2933282042876470714201066988424812924485441837601804039174643976859548208793073768952870837395212158645775114898215938903274061982120963715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-353370254701 : Int) * (1609150597510435201163470356793169947300345585309669124503837555361738773167904624247012525305853778662784416804213140236757708 : Int) * (2933282042876470714201066988424812924485441837601804039174643976859548208793073768952870837395212158645775114898215938903274061982120963715 : Int) = (-568625956494528823540491691517065809854701866826198702483956757190106818464569721708642516405666757692331408555958541815354102718384985308 : Int) * 1845653000851 * 1589292267573581271504421105361923700621105250214012856827648011678912423328935231432965435781134683928143317771740395122768465 := rfl
  have hBridge22 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogH0) = N3.frac (-568625956494528823540491691517065809854701866826198702483956757190106818464569721708642516405666757692331408555958541815354102718384985308) (2933282042876470714201066988424812924485441837601804039174643976859548208793073768952870837395212158645775114898215938903274061982120963715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2933282042876470714201066988424812924485441837601804039174643976859548208793073768952870837395212158645775114898215938903274061982120963715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2933282042876470714201066988424812924485441837601804039174643976859548208793073768952870837395212158645775114898215938903274061982120963715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-568625956494528823540491691517065809854701866826198702483956757190106818464569721708642516405666757692331408555958541815354102718384985308 : Int) * (2933282042876470714201066988424812924485441837601804039174643976859548208793073768952870837395212158645775114898215938903274061982120963715 : Int) = (-1137251912989057647080983383034131619709403733652397404967913514380213636929139443417285032811333515384662817111917083630708205436769970616 : Int) * 1 * 2933282042876470714201066988424812924485441837601804039174643976859548208793073768952870837395212158645775114898215938903274061982120963715 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogH0)) = N3.frac (-1137251912989057647080983383034131619709403733652397404967913514380213636929139443417285032811333515384662817111917083630708205436769970616) (2933282042876470714201066988424812924485441837601804039174643976859548208793073768952870837395212158645775114898215938903274061982120963715) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1562430246688978303482025531940066163251037513025221770307051779844264864216749929746631658594481555227814235251022096699286073975807714225184945201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2883704073421881012688831405364982662083763443954172559616984765156208044083706557535114150794264207314784830232624600037947244582763884136267634470693641366051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (353370254701 : Int) * (3791053160170703696999409227048312686716094285577617167791261198787018100801110129567845673995789451037842477141653065221258500610560996401 : Int) * (2883704073421881012688831405364982662083763443954172559616984765156208044083706557535114150794264207314784830232624600037947244582763884136267634470693641366051 : Int) = (1339645420794552514047083568008591792537155856970493209487068223417387178532385578628940736879753130714811364937062714113413481280515303308717714331101 : Int) * 1845653000851 * 1562430246688978303482025531940066163251037513025221770307051779844264864216749929746631658594481555227814235251022096699286073975807714225184945201 := rfl
  have hBridge32 : ((-q11EdgeS003G004082P04LogY) * q11EdgeS003G004082P04LogP6) = N3.frac (1339645420794552514047083568008591792537155856970493209487068223417387178532385578628940736879753130714811364937062714113413481280515303308717714331101) (2883704073421881012688831405364982662083763443954172559616984765156208044083706557535114150794264207314784830232624600037947244582763884136267634470693641366051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1845653000851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-353370254701 : Int) * (-353370254701 : Int) * (3406434999550301406724201 : Int) = (124870536907449612599401 : Int) * 1845653000851 * 1845653000851 := rfl
  have hBridge37 : (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) = N3.frac (124870536907449612599401) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G004082P04LogY ^ 2) = (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogY) := pow_two q11EdgeS003G004082P04LogY
  have hBridge39 : (q11EdgeS003G004082P04LogY ^ 2) = N3.frac (124870536907449612599401) (3406434999550301406724201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3406434999550301406724201 - (124870536907449612599401 : Int) * 1) * (3406434999550301406724201 : Int) = (3281564462642851794124800 : Int) * 1 * 3406434999550301406724201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G004082P04LogY ^ 2)) = N3.frac (3281564462642851794124800) (3406434999550301406724201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2883704073421881012688831405364982662083763443954172559616984765156208044083706557535114150794264207314784830232624600037947244582763884136267634470693641366051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3406434999550301406724201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2777995414375714913605534738718566287834077042833282801501970277494145763715889585080613436212230590013678028051060257673539508025851343811352887940711501004800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3281564462642851794124800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1339645420794552514047083568008591792537155856970493209487068223417387178532385578628940736879753130714811364937062714113413481280515303308717714331101 : Int) * 3406434999550301406724201 * (2777995414375714913605534738718566287834077042833282801501970277494145763715889585080613436212230590013678028051060257673539508025851343811352887940711501004800 : Int) = (1339645420794552514047083568008591792537155856970493209487068223417387178532385578628940736879753130714811364937062714113413481280515303308717714331101 : Int) * 2883704073421881012688831405364982662083763443954172559616984765156208044083706557535114150794264207314784830232624600037947244582763884136267634470693641366051 * (3281564462642851794124800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G004082P04LogY) * q11EdgeS003G004082P04LogP6) / ((1 : Rat) - (q11EdgeS003G004082P04LogY ^ 2))) = N3.frac (1339645420794552514047083568008591792537155856970493209487068223417387178532385578628940736879753130714811364937062714113413481280515303308717714331101) (2777995414375714913605534738718566287834077042833282801501970277494145763715889585080613436212230590013678028051060257673539508025851343811352887940711501004800) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2777995414375714913605534738718566287834077042833282801501970277494145763715889585080613436212230590013678028051060257673539508025851343811352887940711501004800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1388997707187857456802767369359283143917038521416641400750985138747072881857944792540306718106115295006839014025530128836769754012925671905676443970355750502400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1339645420794552514047083568008591792537155856970493209487068223417387178532385578628940736879753130714811364937062714113413481280515303308717714331101 : Int) * (1388997707187857456802767369359283143917038521416641400750985138747072881857944792540306718106115295006839014025530128836769754012925671905676443970355750502400 : Int) = (1339645420794552514047083568008591792537155856970493209487068223417387178532385578628940736879753130714811364937062714113413481280515303308717714331101 : Int) * 1 * 2777995414375714913605534738718566287834077042833282801501970277494145763715889585080613436212230590013678028051060257673539508025851343811352887940711501004800 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G004082P04LogY) * q11EdgeS003G004082P04LogP6) / ((1 : Rat) - (q11EdgeS003G004082P04LogY ^ 2)))) = N3.frac (1339645420794552514047083568008591792537155856970493209487068223417387178532385578628940736879753130714811364937062714113413481280515303308717714331101) (1388997707187857456802767369359283143917038521416641400750985138747072881857944792540306718106115295006839014025530128836769754012925671905676443970355750502400) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G004082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G004082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G004082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G004082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((186535343269 : Int) * 1099511627776 - (746141373075 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G004082P04LogUp - q11EdgeS003G004082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (746141373075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (746141373075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (746141373075 : Int) = (1 : Int) * 1099511627776 * (746141373075 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G004082P04LogUp - q11EdgeS003G004082P04LogDown) / q11EdgeS003G004082P04LogDown) = N3.frac (1) (746141373075) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2933282042876470714201066988424812924485441837601804039174643976859548208793073768952870837395212158645775114898215938903274061982120963715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1388997707187857456802767369359283143917038521416641400750985138747072881857944792540306718106115295006839014025530128836769754012925671905676443970355750502400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1137251912989057647080983383034131619709403733652397404967913514380213636929139443417285032811333515384662817111917083630708205436769970616 : Int) * 1388997707187857456802767369359283143917038521416641400750985138747072881857944792540306718106115295006839014025530128836769754012925671905676443970355750502400 - (1339645420794552514047083568008591792537155856970493209487068223417387178532385578628940736879753130714811364937062714113413481280515303308717714331101 : Int) * 2933282042876470714201066988424812924485441837601804039174643976859548208793073768952870837395212158645775114898215938903274061982120963715) * (45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200 : Int) = (-17771264152482071277492469893619488609484793252434697376370098147473355840443279515180319352678357609443432106348223105393115729647004782423244827313073989292413 : Int) * 2933282042876470714201066988424812924485441837601804039174643976859548208793073768952870837395212158645775114898215938903274061982120963715 * 1388997707187857456802767369359283143917038521416641400750985138747072881857944792540306718106115295006839014025530128836769754012925671905676443970355750502400 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P04LogY) * q11EdgeS003G004082P04LogP6) / ((1 : Rat) - (q11EdgeS003G004082P04LogY ^ 2))))) = N3.frac (-17771264152482071277492469893619488609484793252434697376370098147473355840443279515180319352678357609443432106348223105393115729647004782423244827313073989292413) (45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G004082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (874269949668870851030184234406592249856229232916816067214632217000072576547854960514643129301105589584840535408830533058422124527483886201616719265398784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-17771264152482071277492469893619488609484793252434697376370098147473355840443279515180319352678357609443432106348223105393115729647004782423244827313073989292413 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200) * (874269949668870851030184234406592249856229232916816067214632217000072576547854960514643129301105589584840535408830533058422124527483886201616719265398784000000000000000000000 : Int) = (873035537476661541518752027116404542313968134619903914040432945803547902019476243860232895141511745833321731706176050097784432763780994694957769437661915525631142099260082231 : Int) * 45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P04LogY) * q11EdgeS003G004082P04LogP6) / ((1 : Rat) - (q11EdgeS003G004082P04LogY ^ 2))))) + ((q11EdgeS003G004082P04LogK : Rat) * L2.lo)) = N3.frac (873035537476661541518752027116404542313968134619903914040432945803547902019476243860232895141511745833321731706176050097784432763780994694957769437661915525631142099260082231) (874269949668870851030184234406592249856229232916816067214632217000072576547854960514643129301105589584840535408830533058422124527483886201616719265398784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2933282042876470714201066988424812924485441837601804039174643976859548208793073768952870837395212158645775114898215938903274061982120963715 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1388997707187857456802767369359283143917038521416641400750985138747072881857944792540306718106115295006839014025530128836769754012925671905676443970355750502400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1137251912989057647080983383034131619709403733652397404967913514380213636929139443417285032811333515384662817111917083630708205436769970616 : Int) * 1388997707187857456802767369359283143917038521416641400750985138747072881857944792540306718106115295006839014025530128836769754012925671905676443970355750502400 + (1339645420794552514047083568008591792537155856970493209487068223417387178532385578628940736879753130714811364937062714113413481280515303308717714331101 : Int) * 2933282042876470714201066988424812924485441837601804039174643976859548208793073768952870837395212158645775114898215938903274061982120963715) * (45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200 : Int) = (-17771264064065473505052003966511973120917734944982410816317546321326853094895725732042871163168268975379725479170673019546976598161715017909234808937704843439747 : Int) * 2933282042876470714201066988424812924485441837601804039174643976859548208793073768952870837395212158645775114898215938903274061982120963715 * 1388997707187857456802767369359283143917038521416641400750985138747072881857944792540306718106115295006839014025530128836769754012925671905676443970355750502400 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P04LogY) * q11EdgeS003G004082P04LogP6) / ((1 : Rat) - (q11EdgeS003G004082P04LogY ^ 2))))) = N3.frac (-17771264064065473505052003966511973120917734944982410816317546321326853094895725732042871163168268975379725479170673019546976598161715017909234808937704843439747) (45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746141373075 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-17771264064065473505052003966511973120917734944982410816317546321326853094895725732042871163168268975379725479170673019546976598161715017909234808937704843439747 : Int) * 746141373075 + (1 : Int) * 45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200) * (45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200 : Int) = (-17771264064004041548600780748602235817226325721957853271135143803170146724028256857231861303052920054513959956649120963387605725103774312611981450122024586636931 : Int) * 45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200 * 746141373075 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P04LogY) * q11EdgeS003G004082P04LogP6) / ((1 : Rat) - (q11EdgeS003G004082P04LogY ^ 2))))) + ((q11EdgeS003G004082P04LogUp - q11EdgeS003G004082P04LogDown) / q11EdgeS003G004082P04LogDown)) = N3.frac (-17771264064004041548600780748602235817226325721957853271135143803170146724028256857231861303052920054513959956649120963387605725103774312611981450122024586636931) (45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G004082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (874269949668870851030184234406592249856229232916816067214632217000072576547854960514643129301105589584840535408830533058422124527483886201616719265398784000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-17771264064004041548600780748602235817226325721957853271135143803170146724028256857231861303052920054513959956649120963387605725103774312611981450122024586636931 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200) * (874269949668870851030184234406592249856229232916816067214632217000072576547854960514643129301105589584840535408830533058422124527483886201616719265398784000000000000000000000 : Int) = (873035539164246031893953500232166325616417364372531416343241304696307367215410304473975053265063341735519233710687039315084111174671868762540666260703879045705159534372911049 : Int) * 45836924337199296074491323188856343749262271206749166224782509578653405101312178153830121697501804735225687462842494251613401882426547172887322651021739766579200 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P04LogY) * q11EdgeS003G004082P04LogP6) / ((1 : Rat) - (q11EdgeS003G004082P04LogY ^ 2))))) + ((q11EdgeS003G004082P04LogUp - q11EdgeS003G004082P04LogDown) / q11EdgeS003G004082P04LogDown)) + ((q11EdgeS003G004082P04LogK : Rat) * L2.hi)) = N3.frac (873035539164246031893953500232166325616417364372531416343241304696307367215410304473975053265063341735519233710687039315084111174671868762540666260703879045705159534372911049) (874269949668870851030184234406592249856229232916816067214632217000072576547854960514643129301105589584840535408830533058422124527483886201616719265398784000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (874269949668870851030184234406592249856229232916816067214632217000072576547854960514643129301105589584840535408830533058422124527483886201616719265398784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1097959189013 : Int) * 874269949668870851030184234406592249856229232916816067214632217000072576547854960514643129301105589584840535408830533058422124527483886201616719265398784000000000000000000000 ≤ (873035537476661541518752027116404542313968134619903914040432945803547902019476243860232895141511745833321731706176050097784432763780994694957769437661915525631142099260082231 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 389415636964230969817331799034858938154397926244322535775824156799886910320289012950310905766429192964496119863443243644964450072763559882814906472543507315414778986423648256 rfl
  have hInt115 : (873035537476661541518752027116404542313968134619903914040432945803547902019476243860232895141511745833321731706176050097784432763780994694957769437661915525631142099260082231 : Int) * 1099511627776 < ((1097959189013 : Int)+1) * 874269949668870851030184234406592249856229232916816067214632217000072576547854960514643129301105589584840535408830533058422124527483886201616719265398784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 484854312704639881212852435371733311701831306672493531438808060200185666227565947564332223534676396620344415545387289413457674454720326318801812792855276684585221013576351743 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P04LogY) * q11EdgeS003G004082P04LogP6) / ((1 : Rat) - (q11EdgeS003G004082P04LogY ^ 2))))) + ((q11EdgeS003G004082P04LogK : Rat) * L2.lo))) = N3.frac (1097959189013) 1099511627776 := root129_rdn_cert (1097959189013 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (874269949668870851030184234406592249856229232916816067214632217000072576547854960514643129301105589584840535408830533058422124527483886201616719265398784000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1097959191136 : Int)-1) * 874269949668870851030184234406592249856229232916816067214632217000072576547854960514643129301105589584840535408830533058422124527483886201616719265398784000000000000000000000 < (873035539164246031893953500232166325616417364372531416343241304696307367215410304473975053265063341735519233710687039315084111174671868762540666260703879045705159534372911049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 707352461589461773230727229374634276144840546706635048683424280658557237949152674058987461568114818353780631518205682433166115103454159772464959208117621400125650885645697023 rfl
  have hInt119 : (873035539164246031893953500232166325616417364372531416343241304696307367215410304473975053265063341735519233710687039315084111174671868762540666260703879045705159534372911049 : Int) * 1099511627776 ≤ (1097959191136 : Int) * 874269949668870851030184234406592249856229232916816067214632217000072576547854960514643129301105589584840535408830533058422124527483886201616719265398784000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 166917488079409077799457005031957973711388686210181018531207936341515338598702286455655667732990771231059903890624850625256009424029726429151760057281162599874349114354302976 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P04LogY) * q11EdgeS003G004082P04LogP6) / ((1 : Rat) - (q11EdgeS003G004082P04LogY ^ 2))))) + ((q11EdgeS003G004082P04LogUp - q11EdgeS003G004082P04LogDown) / q11EdgeS003G004082P04LogDown)) + ((q11EdgeS003G004082P04LogK : Rat) * L2.hi))) = N3.frac (1097959191136) 1099511627776 := root129_rup_cert (1097959191136 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G004082P04LogPositive.lo = N3.frac (1097959189013) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G004082P04LogPositive.hi = N3.frac (34311224723) (34359738368) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1097959189013 : Int) * 1099511627776 = (1097959189013 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G004082P04LogY) * q11EdgeS003G004082P04LogP6) / ((1 : Rat) - (q11EdgeS003G004082P04LogY ^ 2))))) + ((q11EdgeS003G004082P04LogK : Rat) * L2.lo))) = q11EdgeS003G004082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1097959191136 : Int) * 34359738368 = (34311224723 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G004082P04LogY * q11EdgeS003G004082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G004082P04LogY) * q11EdgeS003G004082P04LogP6) / ((1 : Rat) - (q11EdgeS003G004082P04LogY ^ 2))))) + ((q11EdgeS003G004082P04LogUp - q11EdgeS003G004082P04LogDown) / q11EdgeS003G004082P04LogDown)) + ((q11EdgeS003G004082P04LogK : Rat) * L2.hi))) = q11EdgeS003G004082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G004082P04LogValue : QI := ⟨((1097959189013 : Rat) / 1099511627776), ((34311224723 : Rat) / 34359738368)⟩
theorem q11EdgeS003G004082P04LogValue_exact : logI q11EdgeS003G004082P04LogArgument = q11EdgeS003G004082P04LogValue := by
  refine q11LogI082_exact q11EdgeS003G004082P04LogArgument q11EdgeS003G004082P04LogK q11EdgeS003G004082P04LogPositive q11EdgeS003G004082P04LogValue q11EdgeS003G004082P04LogK_exact q11EdgeS003G004082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P04LogArgument = N3.frac (4319500400869111812035446866511399785345481) (1591300619533030512853638941169162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1591300619533030512853638941169162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1591300619533030512853638941169162024999999 rfl
  have hInt7 : (0 : Int) * 1591300619533030512853638941169162025000000 < (4319500400869111812035446866511399785345481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4319500400869111812035446866511399785345480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G004082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P04LogPositive.lo = N3.frac (1097959189013) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G004082P04LogPositive.hi = N3.frac (34311224723) (34359738368) := rfl
  have hBridge11 : q11EdgeS003G004082P04LogValue.lo = N3.frac (1097959189013) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G004082P04LogValue.hi = N3.frac (34311224723) (34359738368) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1097959189013 : Int) * 1099511627776 = (1097959189013 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G004082P04LogPositive.lo = q11EdgeS003G004082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (34311224723 : Int) * 34359738368 = (34311224723 : Int) * 34359738368 := rfl
  have hBridge20 : q11EdgeS003G004082P04LogPositive.hi = q11EdgeS003G004082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G004082P04AtanMagnitude : Rat := ((2060176825917056374691 : Rat) / 274174847175000000000)
def q11EdgeS003G004082P04AtanReduced : Rat := ((274174847175000000000 : Rat) / 2060176825917056374691)
def q11EdgeS003G004082P04AtanRatio : Rat := ((-963477437217056374691 : Rat) / 8514882150843225498764)
def q11EdgeS003G004082P04AtanDown : Rat := ((-124412132377 : Rat) / 1099511627776)
def q11EdgeS003G004082P04AtanUp : Rat := ((-15551516547 : Rat) / 137438953472)
def q11EdgeS003G004082P04AtanIndex : Nat := 1
theorem q11EdgeS003G004082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G004082P04AtanArgument = q11EdgeS003G004082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G004082P04AtanArgument = N3.frac (2060176825917056374691) (274174847175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (0 : Int) * 274174847175000000000 ≤ (2060176825917056374691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2060176825917056374691 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G004082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G004082P04AtanMagnitude = N3.frac (2060176825917056374691) (274174847175000000000) := rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2060176825917056374691 : Int) * 274174847175000000000 = (2060176825917056374691 : Int) * 274174847175000000000 := rfl
  have hBridge11 : q11EdgeS003G004082P04AtanArgument = q11EdgeS003G004082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G004082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G004082P04AtanMagnitude = q11EdgeS003G004082P04AtanReduced := by
  have hBridge1 : q11EdgeS003G004082P04AtanMagnitude = N3.frac (2060176825917056374691) (274174847175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt5 : (1 : Int) * 274174847175000000000 < (2060176825917056374691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1786001978742056374690 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G004082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274174847175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2060176825917056374691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2060176825917056374691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 274174847175000000000 * (2060176825917056374691 : Int) = (274174847175000000000 : Int) * 1 * (2060176825917056374691 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G004082P04AtanMagnitude) = N3.frac (274174847175000000000) (2060176825917056374691) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G004082P04AtanReduced = N3.frac (274174847175000000000) (2060176825917056374691) := rfl
  have hInt14 : (2060176825917056374691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2060176825917056374691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (274174847175000000000 : Int) * 2060176825917056374691 = (274174847175000000000 : Int) * 2060176825917056374691 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G004082P04AtanMagnitude) = q11EdgeS003G004082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G004082P04AtanIndex_exact : atIdx q11EdgeS003G004082P04AtanReduced = q11EdgeS003G004082P04AtanIndex := by
  have hBridge1 : q11EdgeS003G004082P04AtanReduced = N3.frac (274174847175000000000) (2060176825917056374691) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (2060176825917056374691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2060176825917056374690 rfl
  have hInt12 : (1 : Int) * 2060176825917056374691 ≤ (274174847175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 133221951482943625309 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G004082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2060176825917056374691 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2060176825917056374690 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (274174847175000000000 : Int) * 8 < (3 : Int) * 2060176825917056374691 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3987131700351169124072 rfl
  have hBridge25 : q11EdgeS003G004082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G004082P04AtanIndex]
theorem q11EdgeS003G004082P04AtanRatio_exact : (q11EdgeS003G004082P04AtanReduced - (q11EdgeS003G004082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G004082P04AtanReduced * ((q11EdgeS003G004082P04AtanIndex : Rat) / 4)) = q11EdgeS003G004082P04AtanRatio := by
  have hBridge1 : q11EdgeS003G004082P04AtanReduced = N3.frac (274174847175000000000) (2060176825917056374691) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G004082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G004082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G004082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G004082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2060176825917056374691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8240707303668225498764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((274174847175000000000 : Int) * 4 - (1 : Int) * 2060176825917056374691) * (8240707303668225498764 : Int) = (-963477437217056374691 : Int) * 2060176825917056374691 * 4 := rfl
  have hBridge16 : (q11EdgeS003G004082P04AtanReduced - ((q11EdgeS003G004082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-963477437217056374691) (8240707303668225498764) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2060176825917056374691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2060176825917056374691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (274174847175000000000 : Int) * (1 : Int) * (2060176825917056374691 : Int) = (68543711793750000000 : Int) * 2060176825917056374691 * 4 := rfl
  have hBridge22 : (q11EdgeS003G004082P04AtanReduced * ((q11EdgeS003G004082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (68543711793750000000) (2060176825917056374691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2060176825917056374691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2060176825917056374691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 2060176825917056374691 + (68543711793750000000 : Int) * 1) * (2060176825917056374691 : Int) = (2128720537710806374691 : Int) * 1 * 2060176825917056374691 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G004082P04AtanReduced * ((q11EdgeS003G004082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2128720537710806374691) (2060176825917056374691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8240707303668225498764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2060176825917056374691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8514882150843225498764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2128720537710806374691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-963477437217056374691 : Int) * 2060176825917056374691 * (8514882150843225498764 : Int) = (-963477437217056374691 : Int) * 8240707303668225498764 * (2128720537710806374691 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G004082P04AtanReduced - ((q11EdgeS003G004082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P04AtanReduced * ((q11EdgeS003G004082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-963477437217056374691) (8514882150843225498764) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G004082P04AtanRatio = N3.frac (-963477437217056374691) (8514882150843225498764) := rfl
  have hInt35 : (8514882150843225498764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8514882150843225498764 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-963477437217056374691 : Int) * 8514882150843225498764 = (-963477437217056374691 : Int) * 8514882150843225498764 := rfl
  have hBridge38 : ((q11EdgeS003G004082P04AtanReduced - ((q11EdgeS003G004082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G004082P04AtanReduced * ((q11EdgeS003G004082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G004082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G004082P04AtanDown_exact : rdn q11EdgeS003G004082P04AtanRatio = q11EdgeS003G004082P04AtanDown := by
  have hBridge1 : q11EdgeS003G004082P04AtanRatio = N3.frac (-963477437217056374691) (8514882150843225498764) := rfl
  have hInt2 : 0 < (8514882150843225498764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-124412132377 : Int) * 8514882150843225498764 ≤ (-963477437217056374691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5287354958229838864812 rfl
  have hInt4 : (-963477437217056374691 : Int) * 1099511627776 < ((-124412132377 : Int)+1) * 8514882150843225498764 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3227527192613386633951 rfl
  have hBridge5 : (rdn q11EdgeS003G004082P04AtanRatio) = N3.frac (-124412132377) 1099511627776 := root129_rdn_cert (-124412132377 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-124412132377 : Int) * 1099511627776 = (-124412132377 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G004082P04AtanRatio) = q11EdgeS003G004082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G004082P04AtanUp_exact : rup q11EdgeS003G004082P04AtanRatio = q11EdgeS003G004082P04AtanUp := by
  have hBridge1 : q11EdgeS003G004082P04AtanRatio = N3.frac (-963477437217056374691) (8514882150843225498764) := rfl
  have hInt2 : 0 < (8514882150843225498764 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-124412132376 : Int)-1) * 8514882150843225498764 < (-963477437217056374691 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5287354958229838864811 rfl
  have hInt4 : (-963477437217056374691 : Int) * 1099511627776 ≤ (-124412132376 : Int) * 8514882150843225498764 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3227527192613386633952 rfl
  have hBridge5 : (rup q11EdgeS003G004082P04AtanRatio) = N3.frac (-124412132376) 1099511627776 := root129_rup_cert (-124412132376 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G004082P04AtanUp = N3.frac (-15551516547) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-124412132376 : Int) * 137438953472 = (-15551516547 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G004082P04AtanRatio) = q11EdgeS003G004082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G004082P04AtanH0 : Rat := ((8909600352536118150166298814079773232656047190250131392223350942578567470115178789670746036968045461239118523413625540438453 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G004082P04AtanH1 : Rat := ((2448284527218566486163134513983101008749976147837348906439551801205023588275727179160187077311931003 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G004082P04AtanH2 : Rat := ((1213337627616400943261248079006559310721305449607122639947584709767104419413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G004082P04AtanH3 : Rat := ((143262915352870624912093027982682747704508978696799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G004082P04AtanH4 : Rat := ((13158878607617591376736775 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G004082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G004082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G004082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G004082P04AtanP1 : Rat := ((15478378682592171670129 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G004082P04AtanP2 : Rat := ((239580206641723771834368766866859369190876641 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G004082P04AtanP3 : Rat := ((3708313163254284652790606060301263475014054940180899989890583556689 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G004082P04AtanP4 : Rat := ((57398675414491063314159533429185269140573495713360766802771910772794582184632950079442881 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G004082P04AtanP5 : Rat := ((888438433944685857764790735268658559218593304682639446888650709751131348400693977293335739194450816071629401649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G004082P04AtanP6 : Rat := ((13751586516764998819249238956970333258302136627749622436637498331132070071955865128672646691852525591800914220330381024286829276642721 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G004082P04AtanH6_exact : hsum (-q11EdgeS003G004082P04AtanDown ^ 2) 6 0 = q11EdgeS003G004082P04AtanH6 := by
  have hBridge1 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-124412132377 : Int) * (-124412132377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15478378682592171670129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04AtanDown ^ 2) = (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) := pow_two q11EdgeS003G004082P04AtanDown
  have hBridge8 : (q11EdgeS003G004082P04AtanDown ^ 2) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P04AtanDown ^ 2)) = N3.frac (-15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G004082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G004082P04AtanH5_exact : hsum (-q11EdgeS003G004082P04AtanDown ^ 2) 5 1 = q11EdgeS003G004082P04AtanH5 := by
  have hBridge1 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-124412132377 : Int) * (-124412132377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15478378682592171670129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04AtanDown ^ 2) = (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) := pow_two q11EdgeS003G004082P04AtanDown
  have hBridge8 : (q11EdgeS003G004082P04AtanDown ^ 2) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P04AtanDown ^ 2)) = N3.frac (-15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-15478378682592171670129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH6)) = q11EdgeS003G004082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P04AtanDown ^ 2) 5 0 q11EdgeS003G004082P04AtanH6 q11EdgeS003G004082P04AtanH5 q11EdgeS003G004082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_de6ea6372b94c381 : q11EdgeS003G004082P04AtanH4 = N3.frac (13158878607617591376736775) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P04AtanH4_exact : hsum (-q11EdgeS003G004082P04AtanDown ^ 2) 4 2 = q11EdgeS003G004082P04AtanH4 := by
  have hBridge1 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-124412132377 : Int) * (-124412132377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15478378682592171670129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04AtanDown ^ 2) = (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) := pow_two q11EdgeS003G004082P04AtanDown
  have hBridge8 : (q11EdgeS003G004082P04AtanDown ^ 2) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P04AtanDown ^ 2)) = N3.frac (-15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P04AtanH4 = N3.frac (13158878607617591376736775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de6ea6372b94c381
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-15478378682592171670129 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-15478378682592171670129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH5) = N3.frac (-15478378682592171670129) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-15478378682592171670129 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13158878607617591376736775 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH5)) = N3.frac (13158878607617591376736775) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13158878607617591376736775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13158878607617591376736775 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH5)) = q11EdgeS003G004082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P04AtanDown ^ 2) 4 1 q11EdgeS003G004082P04AtanH5 q11EdgeS003G004082P04AtanH4 q11EdgeS003G004082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aec6d10ca29f1da8 : q11EdgeS003G004082P04AtanH3 = N3.frac (143262915352870624912093027982682747704508978696799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P04AtanH3_exact : hsum (-q11EdgeS003G004082P04AtanDown ^ 2) 3 3 = q11EdgeS003G004082P04AtanH3 := by
  have hBridge1 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-124412132377 : Int) * (-124412132377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15478378682592171670129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04AtanDown ^ 2) = (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) := pow_two q11EdgeS003G004082P04AtanDown
  have hBridge8 : (q11EdgeS003G004082P04AtanDown ^ 2) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P04AtanDown ^ 2)) = N3.frac (-15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P04AtanH3 = N3.frac (143262915352870624912093027982682747704508978696799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aec6d10ca29f1da8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P04AtanH4 = N3.frac (13158878607617591376736775) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_de6ea6372b94c381
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-15478378682592171670129 : Int) * (13158878607617591376736775 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-203678106126966284295967208032753034489763293975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH4) = N3.frac (-203678106126966284295967208032753034489763293975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-203678106126966284295967208032753034489763293975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143262915352870624912093027982682747704508978696799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH4)) = N3.frac (143262915352870624912093027982682747704508978696799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143262915352870624912093027982682747704508978696799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143262915352870624912093027982682747704508978696799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH4)) = q11EdgeS003G004082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P04AtanDown ^ 2) 3 2 q11EdgeS003G004082P04AtanH4 q11EdgeS003G004082P04AtanH3 q11EdgeS003G004082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_918a8e105e2f64b1 : q11EdgeS003G004082P04AtanH2 = N3.frac (1213337627616400943261248079006559310721305449607122639947584709767104419413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P04AtanH2_exact : hsum (-q11EdgeS003G004082P04AtanDown ^ 2) 2 4 = q11EdgeS003G004082P04AtanH2 := by
  have hBridge1 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-124412132377 : Int) * (-124412132377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15478378682592171670129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04AtanDown ^ 2) = (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) := pow_two q11EdgeS003G004082P04AtanDown
  have hBridge8 : (q11EdgeS003G004082P04AtanDown ^ 2) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P04AtanDown ^ 2)) = N3.frac (-15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P04AtanH2 = N3.frac (1213337627616400943261248079006559310721305449607122639947584709767104419413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_918a8e105e2f64b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P04AtanH3 = N3.frac (143262915352870624912093027982682747704508978696799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_aec6d10ca29f1da8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-15478378682592171670129 : Int) * (143262915352870624912093027982682747704508978696799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2217477655003879427995417801656644149428178185536259606137677545736217071 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH3) = N3.frac (-2217477655003879427995417801656644149428178185536259606137677545736217071) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2217477655003879427995417801656644149428178185536259606137677545736217071 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1213337627616400943261248079006559310721305449607122639947584709767104419413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH3)) = N3.frac (1213337627616400943261248079006559310721305449607122639947584709767104419413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1213337627616400943261248079006559310721305449607122639947584709767104419413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1213337627616400943261248079006559310721305449607122639947584709767104419413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH3)) = q11EdgeS003G004082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P04AtanDown ^ 2) 2 3 q11EdgeS003G004082P04AtanH3 q11EdgeS003G004082P04AtanH2 q11EdgeS003G004082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_011f9d0fa54989bd : q11EdgeS003G004082P04AtanH1 = N3.frac (2448284527218566486163134513983101008749976147837348906439551801205023588275727179160187077311931003) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P04AtanH1_exact : hsum (-q11EdgeS003G004082P04AtanDown ^ 2) 1 5 = q11EdgeS003G004082P04AtanH1 := by
  have hBridge1 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-124412132377 : Int) * (-124412132377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15478378682592171670129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04AtanDown ^ 2) = (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) := pow_two q11EdgeS003G004082P04AtanDown
  have hBridge8 : (q11EdgeS003G004082P04AtanDown ^ 2) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P04AtanDown ^ 2)) = N3.frac (-15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P04AtanH1 = N3.frac (2448284527218566486163134513983101008749976147837348906439551801205023588275727179160187077311931003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_011f9d0fa54989bd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P04AtanH2 = N3.frac (1213337627616400943261248079006559310721305449607122639947584709767104419413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_918a8e105e2f64b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15478378682592171670129 : Int) * (1213337627616400943261248079006559310721305449607122639947584709767104419413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-18780499270084659003115556642731683616147575484585042849281255829640195000912656116334133099814277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH2) = N3.frac (-18780499270084659003115556642731683616147575484585042849281255829640195000912656116334133099814277) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-18780499270084659003115556642731683616147575484585042849281255829640195000912656116334133099814277 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2448284527218566486163134513983101008749976147837348906439551801205023588275727179160187077311931003 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH2)) = N3.frac (2448284527218566486163134513983101008749976147837348906439551801205023588275727179160187077311931003) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2448284527218566486163134513983101008749976147837348906439551801205023588275727179160187077311931003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2448284527218566486163134513983101008749976147837348906439551801205023588275727179160187077311931003 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH2)) = q11EdgeS003G004082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P04AtanDown ^ 2) 1 4 q11EdgeS003G004082P04AtanH2 q11EdgeS003G004082P04AtanH1 q11EdgeS003G004082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_914bbed6318c6bef : q11EdgeS003G004082P04AtanH0 = N3.frac (8909600352536118150166298814079773232656047190250131392223350942578567470115178789670746036968045461239118523413625540438453) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P04AtanH0_exact : hsum (-q11EdgeS003G004082P04AtanDown ^ 2) 0 6 = q11EdgeS003G004082P04AtanH0 := by
  have hBridge1 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-124412132377 : Int) * (-124412132377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15478378682592171670129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G004082P04AtanDown ^ 2) = (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) := pow_two q11EdgeS003G004082P04AtanDown
  have hBridge8 : (q11EdgeS003G004082P04AtanDown ^ 2) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G004082P04AtanDown ^ 2)) = N3.frac (-15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G004082P04AtanH0 = N3.frac (8909600352536118150166298814079773232656047190250131392223350942578567470115178789670746036968045461239118523413625540438453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_914bbed6318c6bef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G004082P04AtanH1 = N3.frac (2448284527218566486163134513983101008749976147837348906439551801205023588275727179160187077311931003) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_011f9d0fa54989bd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-15478378682592171670129 : Int) * (2448284527218566486163134513983101008749976147837348906439551801205023588275727179160187077311931003 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-37895475035020112991461116910662911896383381903128079734883727834776540173175949720975112147632124686285967471944524109387 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH1) = N3.frac (-37895475035020112991461116910662911896383381903128079734883727834776540173175949720975112147632124686285967471944524109387) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-37895475035020112991461116910662911896383381903128079734883727834776540173175949720975112147632124686285967471944524109387 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8909600352536118150166298814079773232656047190250131392223350942578567470115178789670746036968045461239118523413625540438453 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH1)) = N3.frac (8909600352536118150166298814079773232656047190250131392223350942578567470115178789670746036968045461239118523413625540438453) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8909600352536118150166298814079773232656047190250131392223350942578567470115178789670746036968045461239118523413625540438453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8909600352536118150166298814079773232656047190250131392223350942578567470115178789670746036968045461239118523413625540438453 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G004082P04AtanDown ^ 2)) * q11EdgeS003G004082P04AtanH1)) = q11EdgeS003G004082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G004082P04AtanDown ^ 2) 0 5 q11EdgeS003G004082P04AtanH1 q11EdgeS003G004082P04AtanH0 q11EdgeS003G004082P04AtanH1_exact hBridge33
theorem q11EdgeS003G004082P04AtanP0_exact : (q11EdgeS003G004082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G004082P04AtanP0 := by
  have hBridge1 : q11EdgeS003G004082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G004082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_94f42a8a2b49064c : q11EdgeS003G004082P04AtanP1 = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P04AtanP1_exact : (q11EdgeS003G004082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G004082P04AtanP1 := by
  have hBridge1 : q11EdgeS003G004082P04AtanP1 = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_94f42a8a2b49064c
  have hBridge2 : q11EdgeS003G004082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-124412132377 : Int) * (-124412132377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15478378682592171670129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P04AtanDown ^ 2) = (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) := pow_two q11EdgeS003G004082P04AtanDown
  have hBridge10 : (q11EdgeS003G004082P04AtanDown ^ 2) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (15478378682592171670129 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15478378682592171670129 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P04AtanP0 * (q11EdgeS003G004082P04AtanDown ^ 2)) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15478378682592171670129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (15478378682592171670129 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P04AtanP0 * (q11EdgeS003G004082P04AtanDown ^ 2)) = q11EdgeS003G004082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P04AtanDown ^ 2) 0 q11EdgeS003G004082P04AtanP0 q11EdgeS003G004082P04AtanP1 q11EdgeS003G004082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_468794ff0c812b72 : q11EdgeS003G004082P04AtanP2 = N3.frac (239580206641723771834368766866859369190876641) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P04AtanP2_exact : (q11EdgeS003G004082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G004082P04AtanP2 := by
  have hBridge1 : q11EdgeS003G004082P04AtanP2 = N3.frac (239580206641723771834368766866859369190876641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_468794ff0c812b72
  have hBridge2 : q11EdgeS003G004082P04AtanP1 = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_94f42a8a2b49064c
  have hBridge3 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-124412132377 : Int) * (-124412132377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15478378682592171670129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P04AtanDown ^ 2) = (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) := pow_two q11EdgeS003G004082P04AtanDown
  have hBridge10 : (q11EdgeS003G004082P04AtanDown ^ 2) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15478378682592171670129 : Int) * (15478378682592171670129 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (239580206641723771834368766866859369190876641 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P04AtanP1 * (q11EdgeS003G004082P04AtanDown ^ 2)) = N3.frac (239580206641723771834368766866859369190876641) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (239580206641723771834368766866859369190876641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (239580206641723771834368766866859369190876641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P04AtanP1 * (q11EdgeS003G004082P04AtanDown ^ 2)) = q11EdgeS003G004082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P04AtanDown ^ 2) 1 q11EdgeS003G004082P04AtanP1 q11EdgeS003G004082P04AtanP2 q11EdgeS003G004082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f38121a056909005 : q11EdgeS003G004082P04AtanP3 = N3.frac (3708313163254284652790606060301263475014054940180899989890583556689) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P04AtanP3_exact : (q11EdgeS003G004082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G004082P04AtanP3 := by
  have hBridge1 : q11EdgeS003G004082P04AtanP3 = N3.frac (3708313163254284652790606060301263475014054940180899989890583556689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f38121a056909005
  have hBridge2 : q11EdgeS003G004082P04AtanP2 = N3.frac (239580206641723771834368766866859369190876641) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_468794ff0c812b72
  have hBridge3 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-124412132377 : Int) * (-124412132377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15478378682592171670129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P04AtanDown ^ 2) = (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) := pow_two q11EdgeS003G004082P04AtanDown
  have hBridge10 : (q11EdgeS003G004082P04AtanDown ^ 2) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (239580206641723771834368766866859369190876641 : Int) * (15478378682592171670129 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3708313163254284652790606060301263475014054940180899989890583556689 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P04AtanP2 * (q11EdgeS003G004082P04AtanDown ^ 2)) = N3.frac (3708313163254284652790606060301263475014054940180899989890583556689) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3708313163254284652790606060301263475014054940180899989890583556689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3708313163254284652790606060301263475014054940180899989890583556689 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P04AtanP2 * (q11EdgeS003G004082P04AtanDown ^ 2)) = q11EdgeS003G004082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P04AtanDown ^ 2) 2 q11EdgeS003G004082P04AtanP2 q11EdgeS003G004082P04AtanP3 q11EdgeS003G004082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fd41a1a2c1ac82da : q11EdgeS003G004082P04AtanP4 = N3.frac (57398675414491063314159533429185269140573495713360766802771910772794582184632950079442881) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P04AtanP4_exact : (q11EdgeS003G004082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G004082P04AtanP4 := by
  have hBridge1 : q11EdgeS003G004082P04AtanP4 = N3.frac (57398675414491063314159533429185269140573495713360766802771910772794582184632950079442881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fd41a1a2c1ac82da
  have hBridge2 : q11EdgeS003G004082P04AtanP3 = N3.frac (3708313163254284652790606060301263475014054940180899989890583556689) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f38121a056909005
  have hBridge3 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-124412132377 : Int) * (-124412132377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15478378682592171670129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P04AtanDown ^ 2) = (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) := pow_two q11EdgeS003G004082P04AtanDown
  have hBridge10 : (q11EdgeS003G004082P04AtanDown ^ 2) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3708313163254284652790606060301263475014054940180899989890583556689 : Int) * (15478378682592171670129 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (57398675414491063314159533429185269140573495713360766802771910772794582184632950079442881 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P04AtanP3 * (q11EdgeS003G004082P04AtanDown ^ 2)) = N3.frac (57398675414491063314159533429185269140573495713360766802771910772794582184632950079442881) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (57398675414491063314159533429185269140573495713360766802771910772794582184632950079442881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (57398675414491063314159533429185269140573495713360766802771910772794582184632950079442881 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P04AtanP3 * (q11EdgeS003G004082P04AtanDown ^ 2)) = q11EdgeS003G004082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P04AtanDown ^ 2) 3 q11EdgeS003G004082P04AtanP3 q11EdgeS003G004082P04AtanP4 q11EdgeS003G004082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0b722c992f28f90c : q11EdgeS003G004082P04AtanP5 = N3.frac (888438433944685857764790735268658559218593304682639446888650709751131348400693977293335739194450816071629401649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P04AtanP5_exact : (q11EdgeS003G004082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G004082P04AtanP5 := by
  have hBridge1 : q11EdgeS003G004082P04AtanP5 = N3.frac (888438433944685857764790735268658559218593304682639446888650709751131348400693977293335739194450816071629401649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b722c992f28f90c
  have hBridge2 : q11EdgeS003G004082P04AtanP4 = N3.frac (57398675414491063314159533429185269140573495713360766802771910772794582184632950079442881) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fd41a1a2c1ac82da
  have hBridge3 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-124412132377 : Int) * (-124412132377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15478378682592171670129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P04AtanDown ^ 2) = (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) := pow_two q11EdgeS003G004082P04AtanDown
  have hBridge10 : (q11EdgeS003G004082P04AtanDown ^ 2) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (57398675414491063314159533429185269140573495713360766802771910772794582184632950079442881 : Int) * (15478378682592171670129 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (888438433944685857764790735268658559218593304682639446888650709751131348400693977293335739194450816071629401649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P04AtanP4 * (q11EdgeS003G004082P04AtanDown ^ 2)) = N3.frac (888438433944685857764790735268658559218593304682639446888650709751131348400693977293335739194450816071629401649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (888438433944685857764790735268658559218593304682639446888650709751131348400693977293335739194450816071629401649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (888438433944685857764790735268658559218593304682639446888650709751131348400693977293335739194450816071629401649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P04AtanP4 * (q11EdgeS003G004082P04AtanDown ^ 2)) = q11EdgeS003G004082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P04AtanDown ^ 2) 4 q11EdgeS003G004082P04AtanP4 q11EdgeS003G004082P04AtanP5 q11EdgeS003G004082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d22eb0cbcbd7a61c : q11EdgeS003G004082P04AtanP6 = N3.frac (13751586516764998819249238956970333258302136627749622436637498331132070071955865128672646691852525591800914220330381024286829276642721) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P04AtanP6_exact : (q11EdgeS003G004082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G004082P04AtanP6 := by
  have hBridge1 : q11EdgeS003G004082P04AtanP6 = N3.frac (13751586516764998819249238956970333258302136627749622436637498331132070071955865128672646691852525591800914220330381024286829276642721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d22eb0cbcbd7a61c
  have hBridge2 : q11EdgeS003G004082P04AtanP5 = N3.frac (888438433944685857764790735268658559218593304682639446888650709751131348400693977293335739194450816071629401649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b722c992f28f90c
  have hBridge3 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-124412132377 : Int) * (-124412132377 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (15478378682592171670129 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G004082P04AtanDown ^ 2) = (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanDown) := pow_two q11EdgeS003G004082P04AtanDown
  have hBridge10 : (q11EdgeS003G004082P04AtanDown ^ 2) = N3.frac (15478378682592171670129) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (888438433944685857764790735268658559218593304682639446888650709751131348400693977293335739194450816071629401649 : Int) * (15478378682592171670129 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13751586516764998819249238956970333258302136627749622436637498331132070071955865128672646691852525591800914220330381024286829276642721 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G004082P04AtanP5 * (q11EdgeS003G004082P04AtanDown ^ 2)) = N3.frac (13751586516764998819249238956970333258302136627749622436637498331132070071955865128672646691852525591800914220330381024286829276642721) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13751586516764998819249238956970333258302136627749622436637498331132070071955865128672646691852525591800914220330381024286829276642721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13751586516764998819249238956970333258302136627749622436637498331132070071955865128672646691852525591800914220330381024286829276642721 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G004082P04AtanP5 * (q11EdgeS003G004082P04AtanDown ^ 2)) = q11EdgeS003G004082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G004082P04AtanDown ^ 2) 5 q11EdgeS003G004082P04AtanP5 q11EdgeS003G004082P04AtanP6 q11EdgeS003G004082P04AtanP5_exact hBridge19
def q11EdgeS003G004082P04AtanSeries : QI := ⟨((-1340048789423491149589847715550150078674514746987928845371094940914346531540126433947852909545932275618995455821798698497504040460652104088098775148953774995141 : Rat) / (3465 * 2 ^ 520)), ((-1340048789411762268638335531694189632954881678610680546674929497573579776813613367534635411199654525922066367429335114708225374189006133509142034749663220975931 : Rat) / (3465 * 2 ^ 520))⟩
def q11EdgeS003G004082P04AtanShifted : QI := ⟨((150065099942052920378549759635511250750537228521218036249007159972352846861987390277540894693101625549835698371923121939965108019711836295456865869368765262624643338307163723 : Rat) / (330448150634765625 * 2 ^ 520)), ((150065099943171473633182586225888391595077381514045005986441932144876660869752672174064885846508782295511143694661342519329407602252105360556140322313480017684893525993007541 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G004082P04AtanPositive : QI := ⟨((1631578975323020597903199615917603797399494373403795498466464400676093889452147454949674033207328706280387073689788895512226685894650363516913380599118438762583177222633608779 : Rat) / (330448150634765625 * 2 ^ 520)), ((1631578975324139151163503591736161004033832377546376283735114505193387313207692539141424576163006961692397784447481745043854896657441630405036123949028899961108319084368046517 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS003G004082P04AtanValue : QI := ⟨((395409286289 : Rat) / 274877906944), ((790818572579 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_61207b9a93649b79 : q11EdgeS003G004082P04AtanSeries.lo = N3.frac (-1340048789423491149589847715550150078674514746987928845371094940914346531540126433947852909545932275618995455821798698497504040460652104088098775148953774995141) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a691c26e7f6722f7 : q11EdgeS003G004082P04AtanSeries.hi = N3.frac (-1340048789411762268638335531694189632954881678610680546674929497573579776813613367534635411199654525922066367429335114708225374189006133509142034749663220975931) (((3465 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P04AtanSeries_exact : atser q11EdgeS003G004082P04AtanRatio = q11EdgeS003G004082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G004082P04AtanRatio q11EdgeS003G004082P04AtanDown q11EdgeS003G004082P04AtanUp q11EdgeS003G004082P04AtanH0 q11EdgeS003G004082P04AtanP6 q11EdgeS003G004082P04AtanSeries
    q11EdgeS003G004082P04AtanDown_exact q11EdgeS003G004082P04AtanUp_exact q11EdgeS003G004082P04AtanH0_exact q11EdgeS003G004082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P04AtanDown = N3.frac (-124412132377) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G004082P04AtanUp = N3.frac (-15551516547) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G004082P04AtanH0 = N3.frac (8909600352536118150166298814079773232656047190250131392223350942578567470115178789670746036968045461239118523413625540438453) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_914bbed6318c6bef
  have hBridge7 : q11EdgeS003G004082P04AtanP6 = N3.frac (13751586516764998819249238956970333258302136627749622436637498331132070071955865128672646691852525591800914220330381024286829276642721) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d22eb0cbcbd7a61c
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-124412132377 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124412132376 rfl
  have hBridge11 : q11EdgeS003G004082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-124412132377 : Int) * (8909600352536118150166298814079773232656047190250131392223350942578567470115178789670746036968045461239118523413625540438453 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1108462378485889398972201932621430858859345362342958250510934845818612461814995615017539496195616607642635236185728754662536981257092781 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanH0) = N3.frac (-1108462378485889398972201932621430858859345362342958250510934845818612461814995615017539496195616607642635236185728754662536981257092781) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G004082P04AtanDown) = N3.frac (124412132377) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-124412132377) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (124412132377 : Int) * (13751586516764998819249238956970333258302136627749622436637498331132070071955865128672646691852525591800914220330381024286829276642721 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1710864202117535362900685012871098508193691156393526398198713737134919682062213007689979458525707541288915605809365108668421855983273359185477817 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G004082P04AtanDown) * q11EdgeS003G004082P04AtanP6) = N3.frac (1710864202117535362900685012871098508193691156393526398198713737134919682062213007689979458525707541288915605809365108668421855983273359185477817) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1710864202117535362900685012871098508193691156393526398198713737134919682062213007689979458525707541288915605809365108668421855983273359185477817 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (131604938624425797146206539451622962168745473568732799861439518241147667850939462129998419886592887791455046600720392974493988921790258398882909 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G004082P04AtanDown) * q11EdgeS003G004082P04AtanP6) / (13 : Rat)) = N3.frac (131604938624425797146206539451622962168745473568732799861439518241147667850939462129998419886592887791455046600720392974493988921790258398882909) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt33 : ((-1108462378485889398972201932621430858859345362342958250510934845818612461814995615017539496195616607642635236185728754662536981257092781 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (131604938624425797146206539451622962168745473568732799861439518241147667850939462129998419886592887791455046600720392974493988921790258398882909 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1340048789423491149589847715550150078674514746987928845371094940914346531540126433947852909545932275618995455821798698497504040460652104088098775148953774995141 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanH0) - (((-q11EdgeS003G004082P04AtanDown) * q11EdgeS003G004082P04AtanP6) / (13 : Rat))) = N3.frac (-1340048789423491149589847715550150078674514746987928845371094940914346531540126433947852909545932275618995455821798698497504040460652104088098775148953774995141) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt38 : ((-1108462378485889398972201932621430858859345362342958250510934845818612461814995615017539496195616607642635236185728754662536981257092781 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (131604938624425797146206539451622962168745473568732799861439518241147667850939462129998419886592887791455046600720392974493988921790258398882909 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1340048789422579127365180444775926867356114999860099439239263622611306755678715280609645899073371386569181367109403915024561048137338860744870768658249516435771 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanH0) + (((-q11EdgeS003G004082P04AtanDown) * q11EdgeS003G004082P04AtanP6) / (13 : Rat))) = N3.frac (-1340048789422579127365180444775926867356114999860099439239263622611306755678715280609645899073371386569181367109403915024561048137338860744870768658249516435771) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-15551516547 : Int) * 1099511627776 - (-124412132377 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G004082P04AtanUp - q11EdgeS003G004082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt48 : ((-1340048789422579127365180444775926867356114999860099439239263622611306755678715280609645899073371386569181367109403915024561048137338860744870768658249516435771 : Int) * 1099511627776 + (1 : Int) * ((3465 * 2 ^ 520 : Nat) : Int)) * (((3465 * 2 ^ 520 : Nat) : Int) : Int) = (-1340048789411762268638335531694189632954881678610680546674929497573579776813613367534635411199654525922066367429335114708225374189006133509142034749663220975931 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanH0) + (((-q11EdgeS003G004082P04AtanDown) * q11EdgeS003G004082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P04AtanUp - q11EdgeS003G004082P04AtanDown)) = N3.frac (-1340048789411762268638335531694189632954881678610680546674929497573579776813613367534635411199654525922066367429335114708225374189006133509142034749663220975931) (((3465 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G004082P04AtanSeries.lo = N3.frac (-1340048789423491149589847715550150078674514746987928845371094940914346531540126433947852909545932275618995455821798698497504040460652104088098775148953774995141) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61207b9a93649b79
  have hBridge53 : q11EdgeS003G004082P04AtanSeries.hi = N3.frac (-1340048789411762268638335531694189632954881678610680546674929497573579776813613367534635411199654525922066367429335114708225374189006133509142034749663220975931) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a691c26e7f6722f7
  have hInt54 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt55 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt56 : (-1340048789423491149589847715550150078674514746987928845371094940914346531540126433947852909545932275618995455821798698497504040460652104088098775148953774995141 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1340048789423491149589847715550150078674514746987928845371094940914346531540126433947852909545932275618995455821798698497504040460652104088098775148953774995141 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanH0) - (((-q11EdgeS003G004082P04AtanDown) * q11EdgeS003G004082P04AtanP6) / (13 : Rat))) = q11EdgeS003G004082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt59 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt60 : (-1340048789411762268638335531694189632954881678610680546674929497573579776813613367534635411199654525922066367429335114708225374189006133509142034749663220975931 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) = (-1340048789411762268638335531694189632954881678610680546674929497573579776813613367534635411199654525922066367429335114708225374189006133509142034749663220975931 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G004082P04AtanDown * q11EdgeS003G004082P04AtanH0) + (((-q11EdgeS003G004082P04AtanDown) * q11EdgeS003G004082P04AtanP6) / (13 : Rat))) + (q11EdgeS003G004082P04AtanUp - q11EdgeS003G004082P04AtanDown)) = q11EdgeS003G004082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0a029bce5092fab4 : q11EdgeS003G004082P04AtanShifted.lo = N3.frac (150065099942052920378549759635511250750537228521218036249007159972352846861987390277540894693101625549835698371923121939965108019711836295456865869368765262624643338307163723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_823910b3f0c15362 : q11EdgeS003G004082P04AtanShifted.hi = N3.frac (150065099943171473633182586225888391595077381514045005986441932144876660869752672174064885846508782295511143694661342519329407602252105360556140322313480017684893525993007541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P04AtanShifted_exact : atanS q11EdgeS003G004082P04AtanReduced = q11EdgeS003G004082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G004082P04AtanReduced q11EdgeS003G004082P04AtanRatio q11EdgeS003G004082P04AtanIndex q11EdgeS003G004082P04AtanSeries q11EdgeS003G004082P04AtanShifted
    q11EdgeS003G004082P04AtanIndex_exact q11EdgeS003G004082P04AtanRatio_exact q11EdgeS003G004082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G004082P04AtanSeries.lo = N3.frac (-1340048789423491149589847715550150078674514746987928845371094940914346531540126433947852909545932275618995455821798698497504040460652104088098775148953774995141) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_61207b9a93649b79
  have hBridge9 : q11EdgeS003G004082P04AtanSeries.hi = N3.frac (-1340048789411762268638335531694189632954881678610680546674929497573579776813613367534635411199654525922066367429335114708225374189006133509142034749663220975931) (((3465 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a691c26e7f6722f7
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((244978663126864154172 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1340048789423491149589847715550150078674514746987928845371094940914346531540126433947852909545932275618995455821798698497504040460652104088098775148953774995141 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (150065099942052920378549759635511250750537228521218036249007159972352846861987390277540894693101625549835698371923121939965108019711836295456865869368765262624643338307163723 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G004082P04AtanSeries.lo) = N3.frac (150065099942052920378549759635511250750537228521218036249007159972352846861987390277540894693101625549835698371923121939965108019711836295456865869368765262624643338307163723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((3465 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt17 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt18 : ((244978663126864154174 : Int) * ((3465 * 2 ^ 520 : Nat) : Int) + (-1340048789411762268638335531694189632954881678610680546674929497573579776813613367534635411199654525922066367429335114708225374189006133509142034749663220975931 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (150065099943171473633182586225888391595077381514045005986441932144876660869752672174064885846508782295511143694661342519329407602252105360556140322313480017684893525993007541 : Int) * 1000000000000000000000 * ((3465 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G004082P04AtanSeries.hi) = N3.frac (150065099943171473633182586225888391595077381514045005986441932144876660869752672174064885846508782295511143694661342519329407602252105360556140322313480017684893525993007541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G004082P04AtanShifted.lo = N3.frac (150065099942052920378549759635511250750537228521218036249007159972352846861987390277540894693101625549835698371923121939965108019711836295456865869368765262624643338307163723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a029bce5092fab4
  have hBridge21 : q11EdgeS003G004082P04AtanShifted.hi = N3.frac (150065099943171473633182586225888391595077381514045005986441932144876660869752672174064885846508782295511143694661342519329407602252105360556140322313480017684893525993007541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_823910b3f0c15362
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (150065099942052920378549759635511250750537228521218036249007159972352846861987390277540894693101625549835698371923121939965108019711836295456865869368765262624643338307163723 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (150065099942052920378549759635511250750537228521218036249007159972352846861987390277540894693101625549835698371923121939965108019711836295456865869368765262624643338307163723 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G004082P04AtanSeries.lo) = q11EdgeS003G004082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt27 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt28 : (150065099943171473633182586225888391595077381514045005986441932144876660869752672174064885846508782295511143694661342519329407602252105360556140322313480017684893525993007541 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (150065099943171473633182586225888391595077381514045005986441932144876660869752672174064885846508782295511143694661342519329407602252105360556140322313480017684893525993007541 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G004082P04AtanSeries.hi) = q11EdgeS003G004082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G004082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_551a1450232ac1ae : q11EdgeS003G004082P04AtanPositive.lo = N3.frac (1631578975323020597903199615917603797399494373403795498466464400676093889452147454949674033207328706280387073689788895512226685894650363516913380599118438762583177222633608779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e9e616f7e96fae9d : q11EdgeS003G004082P04AtanPositive.hi = N3.frac (1631578975324139151163503591736161004033832377546376283735114505193387313207692539141424576163006961692397784447481745043854896657441630405036123949028899961108319084368046517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G004082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G004082P04AtanPositive_exact : atanP q11EdgeS003G004082P04AtanMagnitude = q11EdgeS003G004082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G004082P04AtanMagnitude q11EdgeS003G004082P04AtanReduced q11EdgeS003G004082P04AtanShifted q11EdgeS003G004082P04AtanPositive
    q11EdgeS003G004082P04AtanReduced_exact q11EdgeS003G004082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P04AtanMagnitude = N3.frac (2060176825917056374691) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (1 : Int) * 274174847175000000000 < (2060176825917056374691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1786001978742056374690 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G004082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G004082P04AtanShifted.lo = N3.frac (150065099942052920378549759635511250750537228521218036249007159972352846861987390277540894693101625549835698371923121939965108019711836295456865869368765262624643338307163723) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a029bce5092fab4
  have hBridge24 : q11EdgeS003G004082P04AtanShifted.hi = N3.frac (150065099943171473633182586225888391595077381514045005986441932144876660869752672174064885846508782295511143694661342519329407602252105360556140322313480017684893525993007541) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_823910b3f0c15362
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt32 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt33 : ((157079632679489661923 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (150065099943171473633182586225888391595077381514045005986441932144876660869752672174064885846508782295511143694661342519329407602252105360556140322313480017684893525993007541 : Int) * 100000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1631578975323020597903199615917603797399494373403795498466464400676093889452147454949674033207328706280387073689788895512226685894650363516913380599118438762583177222633608779 : Int) * 100000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P04AtanShifted.hi) = N3.frac (1631578975323020597903199615917603797399494373403795498466464400676093889452147454949674033207328706280387073689788895512226685894650363516913380599118438762583177222633608779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (150065099942052920378549759635511250750537228521218036249007159972352846861987390277540894693101625549835698371923121939965108019711836295456865869368765262624643338307163723 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1631578975324139151163503591736161004033832377546376283735114505193387313207692539141424576163006961692397784447481745043854896657441630405036123949028899961108319084368046517 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P04AtanShifted.lo) = N3.frac (1631578975324139151163503591736161004033832377546376283735114505193387313207692539141424576163006961692397784447481745043854896657441630405036123949028899961108319084368046517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G004082P04AtanPositive.lo = N3.frac (1631578975323020597903199615917603797399494373403795498466464400676093889452147454949674033207328706280387073689788895512226685894650363516913380599118438762583177222633608779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_551a1450232ac1ae
  have hBridge46 : q11EdgeS003G004082P04AtanPositive.hi = N3.frac (1631578975324139151163503591736161004033832377546376283735114505193387313207692539141424576163006961692397784447481745043854896657441630405036123949028899961108319084368046517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9e616f7e96fae9d
  have hInt47 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt48 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt49 : (1631578975323020597903199615917603797399494373403795498466464400676093889452147454949674033207328706280387073689788895512226685894650363516913380599118438762583177222633608779 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1631578975323020597903199615917603797399494373403795498466464400676093889452147454949674033207328706280387073689788895512226685894650363516913380599118438762583177222633608779 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G004082P04AtanShifted.hi) = q11EdgeS003G004082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1631578975324139151163503591736161004033832377546376283735114505193387313207692539141424576163006961692397784447481745043854896657441630405036123949028899961108319084368046517 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1631578975324139151163503591736161004033832377546376283735114505193387313207692539141424576163006961692397784447481745043854896657441630405036123949028899961108319084368046517 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G004082P04AtanShifted.lo) = q11EdgeS003G004082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G004082P04AtanValue_exact : atanI q11EdgeS003G004082P04AtanArgument = q11EdgeS003G004082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G004082P04AtanArgument q11EdgeS003G004082P04AtanMagnitude q11EdgeS003G004082P04AtanPositive q11EdgeS003G004082P04AtanValue
    q11EdgeS003G004082P04AtanMagnitude_exact q11EdgeS003G004082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P04AtanArgument = N3.frac (2060176825917056374691) (274174847175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (274174847175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274174847174999999999 rfl
  have hInt7 : (0 : Int) * 274174847175000000000 ≤ (2060176825917056374691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2060176825917056374691 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G004082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G004082P04AtanPositive.lo = N3.frac (1631578975323020597903199615917603797399494373403795498466464400676093889452147454949674033207328706280387073689788895512226685894650363516913380599118438762583177222633608779) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_551a1450232ac1ae
  have hBridge10 : q11EdgeS003G004082P04AtanPositive.hi = N3.frac (1631578975324139151163503591736161004033832377546376283735114505193387313207692539141424576163006961692397784447481745043854896657441630405036123949028899961108319084368046517) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e9e616f7e96fae9d
  have hInt11 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt12 : (1581637145156 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) ≤ (1631578975323020597903199615917603797399494373403795498466464400676093889452147454949674033207328706280387073689788895512226685894650363516913380599118438762583177222633608779 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38096748897045608211145370222603685129732250148442626884331562136226692470078950964274245849409212221306109015489801360176928397231158329376705515794086651765938243453845504 rfl
  have hInt13 : (1631578975323020597903199615917603797399494373403795498466464400676093889452147454949674033207328706280387073689788895512226685894650363516913380599118438762583177222633608779 : Int) * 1099511627776 < ((1581637145156 : Int)+1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1096133096738967549748424859728159421113334218805479322671628896909083667984140782302778841141516578231476127034709763244516850995918130363601629293924697348234061756546154495 rfl
  have hBridge14 : (rdn q11EdgeS003G004082P04AtanPositive.lo) = N3.frac (1581637145156) 1099511627776 := root129_rdn_cert (1581637145156 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1581637145158 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1631578975324139151163503591736161004033832377546376283735114505193387313207692539141424576163006961692397784447481745043854896657441630405036123949028899961108319084368046517 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 133729219252008747077951434568405929874696185508318557330194198370438957842464013826829989046261548106103175721663448194511618481169491183128706947341921508716702187957256191 rfl
  have hInt17 : (1631578975324139151163503591736161004033832377546376283735114505193387313207692539141424576163006961692397784447481745043854896657441630405036123949028899961108319084368046517 : Int) * 1099511627776 ≤ (1581637145158 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1000500626384004410881618795382357176368370283445603392225766260674871402611755719440223097944664242346679060328536116410182160911979797509849627862376862491283297812042743808 rfl
  have hBridge18 : (rup q11EdgeS003G004082P04AtanPositive.hi) = N3.frac (1581637145158) 1099511627776 := root129_rup_cert (1581637145158 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G004082P04AtanValue.lo = N3.frac (395409286289) (274877906944) := rfl
  have hBridge20 : q11EdgeS003G004082P04AtanValue.hi = N3.frac (790818572579) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1581637145156 : Int) * 274877906944 = (395409286289 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G004082P04AtanPositive.lo) = q11EdgeS003G004082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1581637145158 : Int) * 549755813888 = (790818572579 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G004082P04AtanPositive.hi) = q11EdgeS003G004082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G004082P04 : EV := ⟨⟨((-555343783133 : Rat) / 1099511627776), ((-277671890699 : Rat) / 549755813888)⟩, ⟨((1097959189013 : Rat) / 2199023255552), ((34311224723 : Rat) / 68719476736)⟩, ⟨((395409286289 : Rat) / 274877906944), ((790818572579 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G004082P04AtU_exact : edge q11EdgeS003G004082P04U q11EdgeS003G004082Y = q11EdgeS003G004082P04 := by
  refine q11Edge082_exact q11EdgeS003G004082P04U q11EdgeS003G004082Y q11EdgeS003G004082P04LogArgument q11EdgeS003G004082P04AtanArgument q11EdgeS003G004082P04LogValue q11EdgeS003G004082P04AtanValue q11EdgeS003G004082P04
    q11EdgeS003G004082P04LogArgument_exact q11EdgeS003G004082P04AtanArgument_exact q11EdgeS003G004082P04LogValue_exact q11EdgeS003G004082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G004082P04U = N3.frac (2060176825917056374691) (1261467645059924045000) := rfl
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
  have hInt18 : (0 : Int) * 1261467645059924045000 ≤ (2060176825917056374691 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2060176825917056374691 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G004082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (252293529011984809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 252293529011984808 rfl
  have hInt22 : (0 : Int) * 252293529011984809 ≤ (54834969435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54834969435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G004082P04LogValue.lo = N3.frac (1097959189013) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G004082P04LogValue.hi = N3.frac (34311224723) (34359738368) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1097959189013 : Int) * (2199023255552 : Int) = (1097959189013 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P04LogValue.lo) = N3.frac (1097959189013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (34311224723 : Int) * (68719476736 : Int) = (34311224723 : Int) * 2 * 34359738368 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P04LogValue.hi) = N3.frac (34311224723) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G004082P04AtanValue.lo = N3.frac (395409286289) (274877906944) := rfl
  have hBridge37 : q11EdgeS003G004082P04AtanValue.hi = N3.frac (790818572579) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1097959189013 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1101064066539 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1101064066539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2060176825917056374691 : Int) * (-1101064066539 : Int) * (2773996687613188983561744547840000 : Int) = (-2268386673733643579837785339564449 : Int) * 1261467645059924045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P04LogValue.lo) - (1 : Rat))) = N3.frac (-2268386673733643579837785339564449) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1083592456098901946703806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (54834969435000000 : Int) * (395409286289 : Int) * (1083592456098901946703806464 : Int) = (338785251999569993386171875 : Int) * 252293529011984809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS003G004082Y * q11EdgeS003G004082P04AtanValue.lo) = N3.frac (338785251999569993386171875) (1083592456098901946703806464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1083592456098901946703806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2773996687613188983561744547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2268386673733643579837785339564449 : Int) * 1083592456098901946703806464 + (338785251999569993386171875 : Int) * 2773996687613188983561744547840000) * (2773996687613188983561744547840000 : Int) = (-1401096428614744396769185339564449 : Int) * 2773996687613188983561744547840000 * 1083592456098901946703806464 := rfl
  have hBridge57 : ((q11EdgeS003G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P04AtanValue.lo)) = N3.frac (-1401096428614744396769185339564449) (2773996687613188983561744547840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((34311224723 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-34408252013 : Int) * 68719476736 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P04LogValue.hi) - (1 : Rat)) = N3.frac (-34408252013) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1261467645059924045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86687396487912155736304517120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2060176825917056374691 : Int) * (-34408252013 : Int) * (86687396487912155736304517120000 : Int) = (-70887083417496505575496083002983 : Int) * 1261467645059924045000 * 68719476736 := rfl
  have hBridge67 : (q11EdgeS003G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P04LogValue.hi) - (1 : Rat))) = N3.frac (-70887083417496505575496083002983) (86687396487912155736304517120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (252293529011984809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2167184912197803893407612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (54834969435000000 : Int) * (790818572579 : Int) * (2167184912197803893407612928 : Int) = (677570503999996783169765625 : Int) * 252293529011984809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G004082Y * q11EdgeS003G004082P04AtanValue.hi) = N3.frac (677570503999996783169765625) (2167184912197803893407612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86687396487912155736304517120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2167184912197803893407612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86687396487912155736304517120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-70887083417496505575496083002983 : Int) * 2167184912197803893407612928 + (677570503999996783169765625 : Int) * 86687396487912155736304517120000) * (86687396487912155736304517120000 : Int) = (-43784263257496634248705458002983 : Int) * 86687396487912155736304517120000 * 2167184912197803893407612928 := rfl
  have hBridge77 : ((q11EdgeS003G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P04AtanValue.hi)) = N3.frac (-43784263257496634248705458002983) (86687396487912155736304517120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2773996687613188983561744547840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-555343783133 : Int) * 2773996687613188983561744547840000 ≤ (-1401096428614744396769185339564449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 181373791795998028859488732184576 rfl
  have hInt80 : (-1401096428614744396769185339564449 : Int) * 1099511627776 < ((-555343783133 : Int)+1) * 2773996687613188983561744547840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2592622895817190954702255815655423 rfl
  have hBridge81 : (rdn ((q11EdgeS003G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P04AtanValue.lo))) = N3.frac (-555343783133) 1099511627776 := root129_rdn_cert (-555343783133 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86687396487912155736304517120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-555343781398 : Int)-1) * 86687396487912155736304517120000 < (-43784263257496634248705458002983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8496003501690693950088457224191 rfl
  have hInt84 : (-43784263257496634248705458002983 : Int) * 1099511627776 ≤ (-555343781398 : Int) * 86687396487912155736304517120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78191392986221461786216059895808 rfl
  have hBridge85 : (rup ((q11EdgeS003G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P04AtanValue.hi))) = N3.frac (-555343781398) 1099511627776 := root129_rup_cert (-555343781398 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G004082P04.g.lo = N3.frac (-555343783133) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-555343783133 : Int) * 1099511627776 = (-555343783133 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P04AtanValue.lo))) = q11EdgeS003G004082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G004082P04.g.hi = N3.frac (-277671890699) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-555343781398 : Int) * 549755813888 = (-277671890699 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G004082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G004082Y * q11EdgeS003G004082P04AtanValue.hi))) = q11EdgeS003G004082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G004082P04.l.lo = N3.frac (1097959189013) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1097959189013 : Int) * 2199023255552 = (1097959189013 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P04LogValue.lo) = q11EdgeS003G004082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G004082P04.l.hi = N3.frac (34311224723) (68719476736) := rfl
  have hInt102 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (34311224723 : Int) * 68719476736 = (34311224723 : Int) * 68719476736 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G004082P04LogValue.hi) = q11EdgeS003G004082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G004082P04.a.lo = N3.frac (395409286289) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (395409286289 : Int) * 274877906944 = (395409286289 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS003G004082P04AtanValue.lo = q11EdgeS003G004082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G004082P04.a.hi = N3.frac (790818572579) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (790818572579 : Int) * 549755813888 = (790818572579 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G004082P04AtanValue.hi = q11EdgeS003G004082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G004082P04_exact : edge (q11EdgeS003G004082X - pinnedEdge 4) q11EdgeS003G004082Y = q11EdgeS003G004082P04 := by
  rw [q11EdgeS003G004082P04U_exact]
  exact q11EdgeS003G004082P04AtU_exact

end Li2Lean.P0.Q11Data
end
